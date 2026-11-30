#include "logic/task2.hpp"
#include <stdexcept>

namespace logic::task2 {
    Eliminator::Eliminator (const Proof& in, Proof& out) : source(in), target(out), fs(out.formulas()) {
        if (&in == &out || &in.formulas() != &out.formulas()) throw std::invalid_argument("Use different proofs with the same formula arena");
    }
    Step Eliminator::copy (Step s) {
        auto it = copied.find(s);
        if (it != copied.end()) return it->second;
        auto l = source[s];
        Step n;
        switch(l.rule) {
            case Rule::A1: case Rule::A2: case Rule::A3:
            n = target.axiom(l.formula);
            break;
            case Rule::Hypothesis:
            n = target.hypothesis(l.formula);
            break;
            case Rule::MP: {
                auto a = copy(l.first), b = copy(l.second);
                n = target.mp(a, b);
                break;
            }
            case Rule::Deduction:
            n = discharge(copy(l.first), l.discharged);
            break;
            default: throw std::logic_error("Unknown rule");
        }
        copied[s] = n;
        return n;
    }
    Step Eliminator::discharge (Step s, Formula h) {
        auto key = std::make_pair(s, h);
        auto it = discharged.find(key);
        if (it != discharged.end()) return it->second;
        auto l = target[s];
        Step n;
        if (l.formula == h) n = target.identity(h);
        else if (!l.context.count(h)) n = target.lift(s, h);
        else if (l.rule == Rule::MP) {
            auto a = discharge(l.first, h), ab = discharge(l.second, h);
            auto x = target[l.first].formula;
            auto ax = target.a2(h, x, l.formula);
            n = target.mp(a, target.mp(ab, ax));
        }
        else throw std::logic_error("Unexpected rule during deduction expansion");
        discharged[key] = n;
        return n;
    }
    Step Eliminator::eliminate (Step root) {
        std::string error;
        if (!validate(source, root, source[root].formula, true, error)) throw std::logic_error("Invalid input proof: "+error);
        auto result = copy(root);
        if (!validate(target, result, source[root].formula, false, error)) throw std::logic_error("Invalid output proof: "+error);
        return result;
    }
}
