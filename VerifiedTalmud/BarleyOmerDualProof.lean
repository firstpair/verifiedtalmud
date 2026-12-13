import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 68b:21-23. Rabbi Akiva offers the community parallel and the first-fruits status of the loaves as arguments for barley.
MODEL: Assume the stated wheat and barley alternatives and no other community barley duty. Each premise independently excludes wheat.
-/
namespace Talmud.BarleyOmerDualProof
open Catalog

def test (v : Person) (p f b : Prop) := v=«rabbi-akiva» ∧ ((p → b) ∧ (f → b))

theorem criterion (p f : Prop) :
    ¬test «rabbi-akiva» p f False ↔ p ∨ f := by
  simp [test] at * <;> grind

theorem boundary (p f : Prop) :
    (¬test «rabbi-akiva» p False False ∧ ¬test «rabbi-akiva» False f False) ↔ p ∧ f := by
  simp [test] at * <;> grind

end Talmud.BarleyOmerDualProof
