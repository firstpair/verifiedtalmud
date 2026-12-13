import VerifiedTalmud.Catalog

namespace Talmud.ThreeEpithets
open Catalog
set_option autoImplicit false

/- Keep catalog entries distinct. Coreference belongs to a reading
   that maps textual names to referents. -/
def sameReading {α : Type} (f : Person → α) (beor : α) :=
  beor = f «cushan-rishathayim» ∧ f «cushan-rishathayim» = f «laban»

theorem not_injective {α : Type} (f : Person → α) (b : α)
    (h : sameReading f b) :
    ¬(∀ a c, f a = f c → a = c) := by
  intro hi
  exact (by decide : «cushan-rishathayim» ≠ «laban») (hi _ _ h.2)

theorem substitution {α : Type} (f : Person → α) (b : α)
    (h : sameReading f b) (property : α → Prop) :
    (property b ↔ property (f «laban»)) ∧
    (property (f «cushan-rishathayim») ↔ property b) := by
  rw [h.1,h.2]
  simp

theorem independent_of_spelling :
    ∃ f : Person → Nat, sameReading f 0 ∧
      «cushan-rishathayim» ≠ «laban» ∧ f «jacob» ≠ f «laban» := by
  have a : «laban» ≠ «jacob» := by decide
  have b : «cushan-rishathayim» ≠ «jacob» := by decide
  have c : «cushan-rishathayim» ≠ «laban» := by decide
  exact ⟨fun p => if p = «jacob» then 1 else 0,by simp [sameReading,a,b,c]⟩

end Talmud.ThreeEpithets
