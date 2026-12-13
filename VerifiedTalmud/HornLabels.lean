import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 55b:1-4. Rabbi Yehuda is cited on one pedestal, then challenged with labeled collection horns. Rav Dimi reports a different explanation.
MODEL: Test a universal prohibition on relying on labels against a narrower pedestal rule. Leave the motive behind each practice open.
-/
namespace Talmud.HornLabels
open Catalog

def test (v : Person) (blanket labeledHorns secondStand : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ¬secondStand ∧ (blanket → ¬labeledHorns)

theorem refute (b s : Prop) :
    test «rabbi-yehudah-b-ilai» b True s ↔ ¬b ∧ ¬s := by
  simp [test] at * <;> grind

theorem missingEvidence (s : Prop) :
    (∀ b : Prop, test «rabbi-yehudah-b-ilai» b False s) ↔ ¬s := by
  constructor
  · intro h; exact (h True).2.1
  · intro k b; exact ⟨rfl,k,fun _ => id⟩

end Talmud.HornLabels
