import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 89a:14. Rav Reḥumi challenges a ruling using the shofar restriction. The response separates prior prohibition from subsequent validity.
MODEL: Compare a proposed inference of invalidity with the response preserving fulfillment. Hold the original prohibition fixed.
-/
namespace Talmud.ShofarObjectionScope
open Catalog

def test (v : Person) (inferInvalid used fulfilled : Prop) := v=«rav-rechumi» ∧ (fulfilled → used) ∧ (used → (fulfilled ↔ ¬inferInvalid))

theorem criterion (u f : Prop) :
    test «rav-rechumi» True u f ∧ test «rav-rechumi» False u f ↔ ¬u ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (u f : Prop) :
    test «rav-rechumi» False u f ∧ ¬test «rav-rechumi» True u f ↔ u ∧ f := by
  simp [test] at * <;> grind

end Talmud.ShofarObjectionScope
