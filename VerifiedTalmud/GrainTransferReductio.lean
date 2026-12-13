import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 40a:2. Rava challenges Abaye’s concern by moving from two stalks to opposite ends of one.
MODEL: Test the uniform transfer rule in the reductio, holding the putative leavening premise constant unless Rava identifies the fluid as fruit liquid. External and internal paths are separate.
-/
namespace Talmud.GrainTransferReductio
open Catalog

def test (v : Person) (e i l f : Prop) := (e ∨ i) ∧ l ∧ (v=«abaye» ∨ v=«rava» ∧ ¬f)

theorem criterion (e i : Prop) :
    test «abaye» e i True True ∧ ¬test «abaye» False i True True ↔ e ∧ ¬i := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (e i l f : Prop) :
    test «abaye» e i l f ∧ ¬test «rava» e i l f ↔ (e ∨ i) ∧ l ∧ f := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.GrainTransferReductio
