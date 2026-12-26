#!/usr/bin/env bash
set -euo pipefail

CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

lake env lean --stdin <<'LEAN'
import StableMatchingBound2614

-- Check the strict 2.614^n bound for every nonempty market.
#check (@StableMatchingBound2614.stableMatching_card_lt :
  ∀ {n : ℕ} (p : StableMatching.SMP n), 1 ≤ n →
    (Nat.card p.StableMatching : ℝ) < (1307 / 500 : ℝ) ^ n)
#print axioms StableMatchingBound2614.stableMatching_card_lt

-- Show the definitions specifying the market and the objects counted.
#print StableMatching.SMP
#print StableMatching.SMP.Man
#print StableMatching.SMP.Woman
#print StableMatching.SMP.manRank
#print StableMatching.SMP.womanRank
#print StableMatching.SMP.Man.Prefers
#print StableMatching.SMP.Woman.Prefers
#print StableMatching.SMP.Matching
#print StableMatching.SMP.Matching.partnerOfMan
#print StableMatching.SMP.Matching.partnerOfWoman
#print StableMatching.SMP.Matching.IsBlockingPair
#print StableMatching.SMP.Matching.IsStable
#print StableMatching.SMP.StableMatching

-- Show the weight certificate and the strict exponential comparison.
#check StableMatchingBound2614.Certificate.valid
#print axioms StableMatchingBound2614.Certificate.valid
#check StableMatchingBound2614.Certificate.exp_weight
#print axioms StableMatchingBound2614.Certificate.exp_weight
LEAN
