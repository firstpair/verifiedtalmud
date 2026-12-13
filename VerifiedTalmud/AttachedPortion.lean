import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 74a:7-8. Rav Sheshet explains why a separately listed boiled portion need not be severed.
MODEL: Test two independent exclusions from the whole-roast description only.
-/
namespace Talmud.AttachedPortion
open Catalog

def test (v : Person) (detached boiled : Prop) := v=«rav-sheshet» ∧ ¬detached ∧ ¬boiled

theorem novel (d b : Prop) :
    (¬d ∧ ¬test «rav-sheshet» d b) ↔ ¬d ∧ b := by
  simp [test] at * <;> grind

theorem redundant (d b : Prop) (h : b → d) :
    test «rav-sheshet» d b ↔ ¬d := by
  simp [test] at * <;> grind

end Talmud.AttachedPortion
