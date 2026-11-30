#include "logic/proof.hpp"
#include <algorithm>
#include <functional>
#include <ostream>
#include <stdexcept>

namespace logic {
    int axiom_number(const Formulas& fs, Formula f) {
        auto imp = [&](Formula x) {
            return fs[x].kind == Kind::Imp;
        };
        auto neg = [&](Formula x) {
            return fs[x].kind == Kind::Not;
        };
        if (!imp(f)) return 0;
        auto t = fs[f];
        if (imp(t.right) && fs[t.right].right == t.left) return 1;
        if (imp(t.left) && imp(fs[t.left].right) && imp(t.right)) {
            auto l = fs[t.left], bc = fs[l.right], r = fs[t.right];
            if (imp(r.left) && imp(r.right)) {
                auto ab = fs[r.left], ac = fs[r.right];
                if (ab.left == l.left && ab.right == bc.left && ac.left == l.left && ac.right == bc.right) return 2;
            }
        }
        if (imp(t.left) && imp(t.right)) {
            auto l = fs[t.left], r = fs[t.right];
            if (neg(l.left) && neg(l.right) && imp(r.left)) {
                auto m = fs[r.left];
                if (m.left == l.left && m.right == fs[l.right].left && r.right == fs[l.left].left) return 3;
            }
        }
        return 0;
    }
    Step Proof::add (Line l) {
        if (lines_.size() >= limit_) throw std::runtime_error("Proof node limit reached; use --max-nodes N. This is not a non-tautology result.");
        auto n = static_cast<Step> (lines_.size());
        lines_.push_back(std::move(l));
        return n;
    }
    Step Proof::axiom (Formula f) {
        auto it = axioms_.find(f);
        if (it != axioms_.end()) return it->second;
        int n = axiom_number(fs_, f);
        if (!n) throw std::logic_error("Not an A1-A3 instance");
        Step s = add({f, static_cast<Rule> (n - 1), -1, -1, -1, {}});
        axioms_[f] = s;
        return s;
    }
    Step Proof::a1 (Formula a, Formula b) {
        return axiom(fs_.imp(a, fs_.imp(b, a)));
    }
    Step Proof::a2 (Formula a, Formula b, Formula c) {
        return axiom(fs_.imp(fs_.imp(a, fs_.imp(b, c)), fs_.imp(fs_.imp(a, b), fs_.imp(a, c))));
    }
    Step Proof::a3 (Formula a, Formula b) {
        return axiom(fs_.imp(fs_.imp(fs_.neg(b), fs_.neg(a)), fs_.imp(fs_.imp(fs_.neg(b), a), b)));
    }
    Step Proof::hypothesis (Formula f) {
        auto it = hypotheses_.find(f);
        if (it != hypotheses_.end()) return it->second;
        auto s = add({f, Rule::Hypothesis, -1, -1, -1, {f}});
        hypotheses_[f] = s;
        return s;
    }
    Step Proof::mp (Step a, Step ab) {
        auto key = std::make_pair(a, ab);
        auto it = mp_.find(key);
        if (it != mp_.end()) return it->second;
        auto x = (*this)[a], y = (*this)[ab];
        auto f = fs_[y.formula];
        if (f.kind != Kind::Imp || f.left != x.formula) throw std::logic_error("Invalid MP");
        auto context = x.context;
        context.insert(y.context.begin(), y.context.end());
        auto s = add({f.right, Rule::MP, a, ab, -1, context});
        mp_[key] = s;
        return s;
    }
    Step Proof::deduct (Step s, Formula h) {
        auto key = std::make_pair(s, h);
        auto it = dt_.find(key);
        if (it != dt_.end()) return it->second;
        auto x = (*this)[s];
        auto ctx = x.context;
        ctx.erase(h);
        auto n = add({fs_.imp(h, x.formula), Rule::Deduction, s, -1, h, ctx});
        dt_[key] = n;
        return n;
    }
    Step Proof::lift (Step s, Formula h) {
        return mp(s, a1((*this)[s].formula,h));
    }
    Step Proof::identity (Formula a) {
        auto aa = fs_.imp(a, a);
        auto x = a1(a, aa), y = a1(a, a), z = a2(a, aa, a);
        return mp(y, mp(x, z));
    }
    std::vector<Step> Proof::reachable (Step root) const {
        std::vector<bool> used(size(), false);
        std::vector<Step> stack{root};
        while (!stack.empty()) {
            Step s = stack.back();
            stack.pop_back();
            if (used.at(static_cast<std::size_t> (s))) continue;
            used[s] = true;
            auto l = (*this)[s];
            if (l.rule == Rule::MP) {
                stack.push_back(l.first);
                stack.push_back(l.second);
            }
            if (l.rule == Rule::Deduction) stack.push_back(l.first);
        }
        std::vector<Step> out;
        for (std::size_t i = 0; i < size(); ++i) if (used[i]) out.push_back(static_cast<Step> (i));
        return out;
    }
    bool validate_lines (const Formulas& fs, const std::vector<Line>& ls, Step root, Formula goal, bool dt, std::string& error) {
        try {
            if(root < 0 || static_cast<std::size_t> (root) >= ls.size()) throw std::logic_error("Bad root");
            for (std::size_t i = 0; i < ls.size(); ++i) {
                auto l = ls[i];
                std::set<Formula> ctx;
                auto prev = [&](Step s)->const Line& {
                    if (s < 0 || static_cast<std::size_t> (s) >= i) throw std::logic_error("Forward/invalid reference");
                    return ls[s];
                };
                switch (l.rule) {
                case Rule::A1: case Rule::A2: case Rule::A3:
                    if (axiom_number(fs, l.formula) != static_cast<int> (l.rule) + 1) throw std::logic_error("Bad axiom");
                    break;
                case Rule::Hypothesis:
                    if (!dt) throw std::logic_error("Hypothesis in closed Hilbert proof");
                    ctx.insert(l.formula);
                    break;
                case Rule::MP: {
                    auto a = prev(l.first), b = prev(l.second);
                    auto e = fs[b.formula];
                    if (e.kind != Kind::Imp || e.left != a.formula || e.right != l.formula) throw std::logic_error("Bad MP");
                    ctx = a.context;
                    ctx.insert(b.context.begin(), b.context.end());
                    break;
                }
                case Rule::Deduction: {
                    if (!dt) throw std::logic_error("Deduction forbidden");
                    auto a = prev(l.first);
                    auto e = fs[l.formula];
                    if (e.kind != Kind::Imp || e.left != l.discharged || e.right != a.formula) throw std::logic_error("Bad DT");
                    ctx = a.context;
                    ctx.erase(l.discharged);
                    break;
                }
                default: throw std::logic_error("Unknown rule");
                }
                if (ctx != l.context) throw std::logic_error("Wrong context at line "+std::to_string(i+1));
            }
            if (ls[root].formula != goal || !ls[root].context.empty()) throw std::logic_error("Wrong goal or open assumptions");
            error.clear();
            return true;
        } catch(const std::exception& e) {
            error = e.what();
            return false;
        }
    }
    bool validate (const Proof& p, Step root, Formula goal, bool dt, std::string& error) {
        auto nodes = p.reachable(root);
        std::map<Step, Step> ids;
        std::vector<Line> lines;
        for (Step s: nodes) {
            auto l = p[s];
            if (l.first >= 0) l.first = ids.at(l.first);
            if (l.second >= 0) l.second = ids.at(l.second);
            ids[s] = static_cast<Step> (lines.size());
            lines.push_back(l);
        }
        return validate_lines(p.formulas(), lines, ids.at(root), goal, dt, error);
    }
    void print_proof (std::ostream& out, const Proof& p, Step root) {
        auto nodes = p.reachable(root);
        std::map<Step, int> ids;
        const auto& fs = p.formulas();
        int n = 0;
        for (Step s: nodes) {
            ids[s] = ++n;
            auto l = p[s];
            out << n << ". {";
            bool first = true;
            for (auto h: l.context) {
                if (!first) out << ", ";
                out << fs.str(h);
                first = false;
            }
            out << "} |- " << fs.str(l.formula) << "    [";
            if (l.rule <= Rule::A3) out << "A" << (static_cast<int> (l.rule) + 1);
            else if (l.rule == Rule::Hypothesis) out << "Hypothesis";
            else if (l.rule == Rule::MP) out << "MP " << ids.at(l.first) << ", " << ids.at(l.second);
            else out << "DT " << ids.at(l.first) << "; discharge " << fs.str(l.discharged);
            out << "]\n";
        }
        out << "RESULT: {} |- " << fs.str(p[root].formula) << "\nLines: " << nodes.size() << "\n";
    }
}
