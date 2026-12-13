import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 2:1:3. Jonah argues from buying wine. The Caesarean answer supplies a possible culinary use counted as food.
MODEL: Test whether permission to buy forces inclusion of drinking in eating. Assume the only available readings are beverage or culinary use.
-/
namespace Talmud.WineAuxiliaryAlternative
open Catalog

def test (v : Person) (purchase auxiliary drinkingIncluded : Prop) := v=«rabbi-yonah» ∧ (purchase → auxiliary ∨ drinkingIncluded)

theorem criterion (p a : Prop) :
    (∀ d, test «rabbi-yonah» p a d → d) ↔ p ∧ ¬a := by
  constructor
  · intro h
    have k := h False
    simp [test] at k <;> grind
  · simp [test] <;> grind

theorem boundary (p a : Prop) :
    test «rabbi-yonah» p a False ∧ test «rabbi-yonah» p a True ↔ ¬p ∨ a := by
  simp [test] at * <;> grind

end Talmud.WineAuxiliaryAlternative
