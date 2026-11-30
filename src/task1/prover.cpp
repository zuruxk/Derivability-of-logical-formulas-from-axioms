#include "logic/task1.hpp"
#include <stdexcept>
namespace logic::task1 {
    Step Prover::dne (Formula x) {
        auto it = dne_cache.find(x);
        if (it != dne_cache.end()) return it->second;
        auto nx = fs.neg(x), nnx = fs.neg(nx);
        auto h = p.hypothesis(nnx);
        auto left = p.lift(h, nx);
        auto result = p.mp(p.identity(nx), p.mp(left, p.a3(nx, x)));
        return dne_cache[x] = p.deduct(result, nnx);
    }
    Step Prover::dni (Formula x) {
        auto it = dni_cache.find(x);
        if (it != dni_cache.end()) return it->second;
        auto nnx = fs.neg(fs.neg(x)), nnnx = fs.neg(nnx);
        auto right = p.lift(p.hypothesis(x), nnnx);
        auto result = p.mp(right, p.mp(dne(fs.neg(x)), p.a3(x, nnx)));
        return dni_cache[x] = p.deduct(result, x);
    }
    Step Prover::explode (Step positive, Step negative, Formula y) {
        auto x = p[positive].formula;
        if (p[negative].formula != fs.neg(x)) throw std::logic_error("Expected contradiction");
        auto ny = fs.neg(y);
        return p.mp(p.lift(positive, ny), p.mp(p.lift(negative, ny), p.a3(x, y)));
    }
    Step Prover::negate (Formula h, Step positive, Step negative) {
        auto x = p[positive].formula;
        if (p[negative].formula != fs.neg(x)) throw std::logic_error("Expected contradiction");
        auto hx = p.deduct(positive, h), hnx = p.deduct(negative, h);
        auto nnh = fs.neg(fs.neg(h));
        auto hp = p.mp(p.hypothesis(nnh), dne(h));
        auto left = p.deduct(p.mp(hp, hnx), nnh);
        auto right = p.deduct(p.mp(hp, hx), nnh);
        return p.mp(right, p.mp(left, p.a3(x, fs.neg(h))));
    }
    Step Prover::cases (Formula v, Step positive, Step negative) {
        auto f = p[positive].formula;
        if (p[negative].formula != f) throw std::logic_error("Different case goals");
        auto vf = p.deduct(positive, v), nvf = p.deduct(negative, fs.neg(v));
        auto nf = fs.neg(f), nf_h = p.hypothesis(nf);
        auto nv = negate(v, p.mp(p.hypothesis(v), vf), nf_h);
        auto contradiction = p.mp(nv, nvf);
        auto nf_f = p.deduct(contradiction, nf);
        return p.mp(nf_f, p.mp(p.identity(nf), p.a3(f, f)));
    }
    Step Prover::signed_formula (Formula f, const std::map<std::string, bool>& val, std::map<Formula, Step>& memo) {
        auto it = memo.find(f);
        if (it != memo.end()) return it->second;
        auto e = fs[f];
        Step result;
        if (e.kind == Kind::Var) result = p.hypothesis(val.at(e.name) ? f : fs.neg(f));
        else if (e.kind == Kind::Not) {
            auto sub = signed_formula(e.left, val, memo);
            result = fs.eval(e.left, val) ? p.mp(sub, dni(e.left)) : sub;
        }
        else {
            auto a = e.left, b = e.right;
            if (fs.eval(b, val)) result = p.lift(signed_formula(b, val, memo), a);
            else if (!fs.eval(a, val)) {
                auto na = signed_formula(a, val, memo);
                result = p.deduct(explode(p.hypothesis(a), na, b), a);
            }
            else {
                auto ap = signed_formula(a, val, memo), nb = signed_formula(b, val, memo);
                auto bp = p.mp(ap, p.hypothesis(f));
                result = negate(f, bp, nb);
            }
        }
        memo[f] = result;
        return result;
    }
    Step Prover::branch (Formula goal, const std::vector<std::string>& vars, std::size_t i, std::map<std::string, bool>& val) {
        if (i == vars.size()) {
            std::map<Formula, Step> memo;
            return signed_formula(goal, val, memo);
        }
        val[vars[i]] = true;
        auto positive = branch(goal, vars, i + 1, val);
        val[vars[i]] = false;
        auto negative = branch(goal, vars, i + 1, val);
        return cases(fs.var(vars[i]), positive, negative);
    }
    Step Prover::prove (Formula goal) {
        std::map<std::string, bool> val;
        if (!tautology(fs, goal, val)) throw std::invalid_argument("Formula is not a tautology");
        if (axiom_number(fs, goal)) return p.axiom(goal);
        auto e = fs[goal];
        if (e.kind == Kind::Imp && e.left == e.right) return p.identity(e.left);
        return branch(goal, fs.variables(goal), 0, val);
    }
}
