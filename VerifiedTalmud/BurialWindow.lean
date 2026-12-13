import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 9:6:2. Abbahu reports Yohanan’s protection from an heirs’ oath from death until burial.
MODEL: Half-open interval of recorded actions. Leave the disputed treatment of other times undecided.
-/
namespace Talmud.BurialWindow
open Catalog

def protectedAt (v : Person) (d b t : Nat) :=
  v=«rabbi-yochanan-b-napacha» ∧ d≤t ∧ t<b

theorem overlap (d b a z : Nat) :
    (∃ t, protectedAt «rabbi-yochanan-b-napacha» d b t ∧ a≤t ∧ t<z) ↔
      max d a < min b z := by
  constructor
  · rintro ⟨_,⟨_,_,_⟩,_,_⟩; omega
  · intro h; exact ⟨max d a, by simp [protectedAt]; omega⟩

theorem shift (d b c t : Nat) (h : d≤b) :
    (protectedAt «rabbi-yochanan-b-napacha» d c t ∧ ¬protectedAt «rabbi-yochanan-b-napacha» d b t) ↔
    b≤t ∧ t<c := by
  simp [protectedAt]; omega

end Talmud.BurialWindow
