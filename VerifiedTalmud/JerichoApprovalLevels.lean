import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 56a:12-13. The question to Rabbi Yehuda distinguishes harvest with approval from unapproved piling without reprimand.
MODEL: In the quoted case track identical absence of reprimand but different approval for harvesting and piling. This tests what follows from the list alone before the answer.
-/
namespace Talmud.JerichoApprovalLevels
open Catalog

def test (v : Person) (h a p : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (¬p ∧ (a ↔ h))

theorem criterion (a p : Prop) :
    (test «rabbi-yehudah-b-ilai» True a p ∨ test «rabbi-yehudah-b-ilai» False a p) ↔ ¬p := by
  simp [test] at * <;> grind

theorem boundary (h a p : Prop) (q : test «rabbi-yehudah-b-ilai» h a p) :
    test «rabbi-yehudah-b-ilai» (¬h) (¬a) p ∧ ¬test «rabbi-yehudah-b-ilai» (¬h) a p := by
  simp [test] at * <;> grind

end Talmud.JerichoApprovalLevels
