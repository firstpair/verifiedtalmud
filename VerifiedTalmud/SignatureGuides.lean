import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 2:3:3. Resh Lakish alternates ink and vermilion while Rabbi Yohanan proposes a cut sheet subsequently qualified by wider cuts.
MODEL: Classify the two reported methods, not all signatures. A stencil must allow the witness latitude and tracing assumes the two pigments as alternatives.
-/
namespace Talmud.SignatureGuides
open Catalog

def test (v : Person) (s w a b : Prop) := v=«rabbi-shimon-b-lakish» ∧ ¬s ∧ (a ↔ ¬b) ∨ v=«rabbi-yochanan-b-napacha» ∧ s ∧ w

theorem criterion (s w a b : Prop) :
    (test «rabbi-shimon-b-lakish» s w a b ∨ test «rabbi-yochanan-b-napacha» s w a b) ↔ ((s → w) ∧ (¬s → (a ↔ ¬b))) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s w a b : Prop) (h : test «rabbi-shimon-b-lakish» s w a b ∨ test «rabbi-yochanan-b-napacha» s w a b) :
    test «rabbi-shimon-b-lakish» s w a (¬b) ∨ test «rabbi-yochanan-b-napacha» s w a (¬b) ↔ s := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.SignatureGuides
