#include "logic/formula.hpp"
#include <functional>
#include <set>

namespace logic {
    Formula Formulas::intern(Kind k, Formula a, Formula b, const std::string& s) {
        auto key = std::make_tuple(k, a, b, s);
        auto it = ids_.find(key);
        if (it != ids_.end()) return it->second;
        Formula id = static_cast<int> (data_.size());
        data_.push_back({k, a, b, s});
        ids_[key] = id;
        return id;
    }
    Formula Formulas::var (const std::string& s) {
        return intern(Kind::Var, -1, -1, s);
    }
    Formula Formulas::neg (Formula a) {
        return intern(Kind::Not, a, -1, "");
    }
    Formula Formulas::imp (Formula a, Formula b) {
        return intern(Kind::Imp, a, b, "");
    }
    std::string Formulas::str (Formula f) const {
        auto e = (*this)[f];
        if (e.kind == Kind::Var) return e.name;
        if (e.kind == Kind::Not) return "!" + str(e.left);
        return "(" + str(e.left) + " -> " + str(e.right) + ")";
    }
    std::vector<std::string> Formulas::variables (Formula f) const {
        std::set<std::string> names;
        std::set<Formula> seen;
        std::function<void(Formula)> visit = [&](Formula x) {
            if (!seen.insert(x).second) return;
            auto e = (*this)[x];
            if (e.kind == Kind::Var) names.insert(e.name);
            else {
                visit(e.left);
                if (e.kind == Kind::Imp) visit(e.right);
            }
        };
        visit(f);
        return {names.begin(), names.end()};
    }
    bool Formulas::eval (Formula f, const std::map<std::string, bool>& v) const {
        auto e = (*this)[f];
        if (e.kind == Kind::Var) return v.at(e.name);
        if (e.kind == Kind::Not) return !eval(e.left, v);
        return !eval(e.left, v) || eval(e.right, v);
    }
    bool tautology (const Formulas& fs, Formula f, std::map<std::string, bool>& counter) {
        auto vars = fs.variables(f);
        std::map<std::string, bool> val;
        std::function<bool(std::size_t)> go = [&](std::size_t i) {
            if (i == vars.size()) {
                if (fs.eval(f, val)) return true;
                counter = val;
                return false;
            }
            val[vars[i]] = false;
            if(!go(i + 1)) return false;
            val[vars[i]] = true;
            return go(i + 1);
        };
        counter.clear();
        return go(0);
    }
}
