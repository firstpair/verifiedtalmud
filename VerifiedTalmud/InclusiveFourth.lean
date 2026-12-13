import VerifiedTalmud.Catalog

namespace Talmud.InclusiveFourth
open Catalog

/- SOURCE: Berakhot 27a:6–8.
MODELING: Count whole numbered hours. A report in hour four tests whether that hour is admitted. Distinguish inclusion from the independent choice of cutoff. -/

def evidence (p : Person) (endHour : Nat) (inclusive : Prop) :=
  p = «rabbi-yehudah-b-bava» ∧ (4 < endHour ∨ 4 = endHour ∧ inclusive)

theorem forces (k : Nat) (h : k ≤ 4) (i : Prop) :
    evidence «rabbi-yehudah-b-bava» k i ↔ k = 4 ∧ i := by
  simp [evidence]
  <;> grind

theorem later (k : Nat) (h : 4 < k) :
    evidence «rabbi-yehudah-b-bava» k True ∧ evidence «rabbi-yehudah-b-bava» k False := by
  simp [evidence,h]

end Talmud.InclusiveFourth
