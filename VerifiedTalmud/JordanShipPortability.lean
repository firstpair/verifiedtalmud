import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 83b:7-9. Ḥanina ben Akavya explains the Jordan boat by loading it on land. The passage contrasts the sea analogy with the sack analogy.
MODEL: Test exemption for wooden river craft only. The latter analogy requires portability both loaded and empty for susceptibility.
-/
namespace Talmud.JordanShipPortability
open Catalog

def test (v : Person) (sea loaded empty : Prop) := v=«rabbi-hananyah-b-akabia» ∧ (sea ∨ ¬loaded ∨ ¬empty)

theorem criterion (l e : Prop) :
    test «rabbi-hananyah-b-akabia» True l e ∧ ¬test «rabbi-hananyah-b-akabia» False l e ↔ l ∧ e := by
  simp [test] at * <;> grind

theorem boundary (e : Prop) :
    (∀ l : Prop, test «rabbi-hananyah-b-akabia» True l e ↔ test «rabbi-hananyah-b-akabia» False l e) ↔ ¬e := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h l
    simp [test,h]

end Talmud.JordanShipPortability
