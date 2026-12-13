import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:3:3. Yose contrasts one formulation with separate clauses about eating and drinking. Compare the asymmetric inclusion in 8:3:7.
MODEL: For qualifying instances of the two acts, count triggered clauses, avoiding a double count for a single undivided prohibition.
-/
namespace Talmud.OathPartitions
open Catalog

def counts (v : Person) (separate : Bool) (food drink : Nat) :=
  if v = «rabbi-yose-b-zevida» then
    if separate then min food 1 + min drink 1 else min (food+drink) 1
  else 0

theorem difference (f d : Nat) :
    counts «rabbi-yose-b-zevida» true f d > counts «rabbi-yose-b-zevida» false f d ↔
    0 < f ∧ 0 < d := by
  simp [counts]
  omega

theorem bound (f d : Nat) :
    counts «rabbi-yose-b-zevida» true f d ≤ counts «rabbi-yose-b-zevida» false f d + 1 := by
  simp [counts]
  omega

theorem drinkAlone (d : Nat) (h : 0 < d) :
    counts «rabbi-yose-b-zevida» false 0 d = 1 ∧ counts «rabbi-yose-b-zevida» true 0 d = 1 := by
  simp [counts]
  omega

end Talmud.OathPartitions
