import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 2:1:7. Rabbi’s glass box ruling is explained by a residual possibility of lice.
MODEL: Model alternative explanations as either crawling things not excluded by inspection or lice within the split bean bound. No statement of how much evidence is required elsewhere.
-/
namespace Talmud.GlassBoxLouseLimit
open Catalog

def test (v : Person) (c l : Prop) (x b : Nat) := v=«rabi» ∧ (((¬c ∨ ¬l ∧ x≤b)))

theorem criterion (x b : Nat) :
    test «rabi» True False x b ∧ ¬test «rabi» True True x b ↔ x≤b := by
  simp [test] at * <;> grind

theorem boundary (x y b : Nat) (q : ¬test «rabi» True False x b) (h : x≤y) :
    ¬test «rabi» True False y b ∧ test «rabi» False False y b := by
  simp [test] at * <;> grind

end Talmud.GlassBoxLouseLimit
