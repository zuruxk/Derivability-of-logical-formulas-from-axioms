#pragma once
#include "logic/proof.hpp"

namespace logic::task2 {
    class Eliminator {
        const Proof& source;
        Proof& target;
        Formulas& fs;
        std::map<Step, Step> copied;
        std::map<std::pair<Step, Formula>, Step> discharged;
        Step copy (Step);
        Step discharge (Step, Formula);
    public:
        Eliminator (const Proof& in, Proof& out);
        Step eliminate (Step root);
    };
}
