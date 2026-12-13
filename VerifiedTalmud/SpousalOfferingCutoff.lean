import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:8:12. Rabbi Judah reads the ketubah to include her offering obligations and distinguishes divorce.
MODEL: Model the support obligation for a qualifying debt presented during marriage versus after release. No assumption about reimbursement of an already discharged debt.
-/
namespace Talmud.SpousalOfferingCutoff
open Catalog

def test (v : Person) (d t : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (t<d)

theorem criterion (d x y : Nat) :
    test «rabbi-yehudah-b-ilai» d x ∧ ¬test «rabbi-yehudah-b-ilai» d y ↔ x<d ∧ d≤y := by
  simp [test] at * <;> grind

theorem boundary (d t k : Nat) (h : test «rabbi-yehudah-b-ilai» d t) :
    test «rabbi-yehudah-b-ilai» d (t+k) ↔ k<d-t := by
  simp [test] at * <;> grind

end Talmud.SpousalOfferingCutoff
