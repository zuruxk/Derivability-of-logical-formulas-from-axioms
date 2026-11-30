#pragma once
#include "logic/proof.hpp"

    namespace logic::task1 {
    class Prover {
        Proof& p;
        Formulas& fs;
        std::map<Formula,Step> dne_cache, dni_cache;
        Step dne (Formula);
        Step dni (Formula);
        Step explode (Step positive, Step negative, Formula result);
        Step negate (Formula assumption, Step positive, Step negative);
        Step cases (Formula variable, Step positive, Step negative);
        Step signed_formula (Formula, const std::map<std::string,bool>&, std::map<Formula, Step>&);
        Step branch (Formula, const std::vector<std::string>&, std::size_t, std::map<std::string, bool>&);
    public:
        explicit Prover (Proof& proof) : p(proof), fs(proof.formulas()) {}
        Step prove (Formula goal);
    };
}
