import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 146b:10. Rav’s refusal to sit was mistaken for a ruling until his public permission and the explanation of respect.
MODEL: Compare prohibition and deference as possible grounds of refusal. Permission rules out prohibition. Hold the refusal fixed, without reading every unused object as prohibited.
-/
namespace Talmud.FeltSeatAlternativeCause
open Catalog

def test (v : Person) (p h d : Prop) := v=«rav» ∧ ((h ∨ d) ∧ (p → ¬h))

theorem criterion (p h d : Prop) (q : test «rav» p h d) (k : p) :
    d ∧ ¬h ∧ ¬test «rav» p h False := by
  simp [test] at * <;> grind

theorem boundary (h d : Prop) (q : test «rav» False h d) :
    test «rav» True h d ↔ ¬h ∧ d := by
  simp [test] at * <;> grind

end Talmud.FeltSeatAlternativeCause
