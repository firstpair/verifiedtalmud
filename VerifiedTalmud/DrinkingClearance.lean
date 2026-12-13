import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 2:2:2. Jeremiah reports a fixed cow-based measure even for a camel or kid.
MODEL: Compare actual clearance to the fixed standard and to a hypothetical animal-specific standard.
-/
namespace Talmud.DrinkingClearance
open Catalog

def adequate (v : Person) (cow room : Nat) := v=«rabbi-yirmeyah» ∧ cow≤room

theorem camel (c a : Nat) :
    (∃ r, adequate «rabbi-yirmeyah» c r ∧ r<a) ↔ c<a := by
  constructor
  · rintro ⟨_,⟨_,_⟩,_⟩; omega
  · intro h; exact ⟨c,⟨rfl,Nat.le_refl c⟩,h⟩

theorem kid (c a : Nat) :
    (∃ r, a≤r ∧ ¬adequate «rabbi-yirmeyah» c r) ↔ a<c := by
  simp [adequate]
  constructor
  · rintro ⟨_,_,_⟩; omega
  · intro h; exact ⟨a,Nat.le_refl _,h⟩

end Talmud.DrinkingClearance
