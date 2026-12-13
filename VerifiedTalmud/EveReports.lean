import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 100b:3-4. The Gemara distinguishes the two eves and the ninth-hour division to reconcile conflicting reports of agreement.
MODEL: Before and after the cutoff only, with starting a meal distinguished from interrupting one.
-/
namespace Talmud.EveReports
open Catalog

def test (v : Person) (late pesach : Prop) := ¬late ∨ (v=«rabbi-yose-b-chalafta» ∧ ¬pesach)

theorem dispute (l p : Prop) :
    (test «rabbi-yose-b-chalafta» l p ∧ ¬test «rabbi-yehudah-b-ilai» l p) ↔ l ∧ ¬p := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem refusal (l p : Prop) :
    (¬test «rabbi-yehudah-b-ilai» l p ∧ ¬test «rabbi-yose-b-chalafta» l p) ↔ l ∧ p := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.EveReports
