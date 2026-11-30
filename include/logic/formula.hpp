#pragma once
#include <map>
#include <string>
#include <tuple>
#include <vector>

namespace logic {
    using Formula = int;
    enum class Kind {
        Var,
        Not,
        Imp
    };
    struct Expr {
        Kind kind;
        Formula left = -1, right = -1;
        std::string name;
    };
    class Formulas {
        std::vector<Expr> data_;
        std::map<std::tuple<Kind, int, int, std::string>, Formula> ids_;
        Formula intern(Kind, Formula, Formula, const std::string&);
    public:
        Formula var(const std::string&);
        Formula neg(Formula);
        Formula imp(Formula, Formula);
        Expr operator[](Formula f) const {
            return data_.at(static_cast<std::size_t> (f));
        }
        std::string str(Formula) const;
        std::vector<std::string> variables(Formula) const;
        bool eval(Formula,const std::map<std::string, bool>&) const;
    };
    Formula parse(Formulas&, const std::string&);
    bool tautology(const Formulas&, Formula, std::map<std::string, bool>& counterexample);
}
