import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 101b:17-18. Rav Sheshet answers the proposed identification of the non-priest as Moses.
MODEL: Restrict candidate explanations to Moses and a private altar with a meal offering. The alternate explanation needs both non-priest access and the disputed meal-offering premise.
-/
namespace Talmud.SheshetAltarAlternative
open Catalog

def test (v : Person) (m a p : Prop) := v=«rav-sheshet» ∧ (m ∨ a ∧ p)

theorem criterion (a p : Prop) :
    (∀ m : Prop, test «rav-sheshet» m a p → m) ↔ ¬a ∨ ¬p := by
  constructor
  · intro h
    have hh := h False
    simp [test] at hh
    grind
  · intro h m q
    simp [test] at q
    grind

theorem boundary (m p : Prop) (q : test «rav-sheshet» m True p) (h : ¬m) :
    p ∧ ¬test «rav-sheshet» m False p := by
  simp [test] at * <;> grind

end Talmud.SheshetAltarAlternative
