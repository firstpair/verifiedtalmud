import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 105b:25. Rav Idi bar Avin’s witness example challenges disqualification from bare loan denial.
MODEL: Treat witness fitness as inconsistent with a disqualifying robbery finding. Compare automatic inference to a model allowing a temporary denial. No identification among namesakes or extrapolation to other claims.
-/
namespace Talmud.LoanDenialDisqualification
open Catalog

def test (d f r : Prop) := (d → f) ∧ (r → ¬f)

theorem criterion (d f r : Prop) (h : test d f r) (q : d) :
    ¬r ∧ ¬(d → r) := by
  simp [test] at * <;> grind

theorem boundary (d f : Prop) (q : d) :
    test d f False ∧ ¬test d f True ↔ f := by
  simp [test] at * <;> grind

end Talmud.LoanDenialDisqualification
