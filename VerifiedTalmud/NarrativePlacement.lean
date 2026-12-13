import VerifiedTalmud.Catalog

namespace Talmud.NarrativePlacement
open Catalog
set_option autoImplicit false

def extendsTo (p : Person) (nerveLaw speciesLaw : Nat) (persists : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ nerveLaw < speciesLaw ∧ persists

theorem chronology (early sinai : Nat) (persists : Prop) :
    (extendsTo «rabbi-yehudah-b-ilai» early sinai persists ∧ ¬extendsTo «rabbi-yehudah-b-ilai» sinai sinai persists) ↔
    early < sinai ∧ persists := by
  unfold extendsTo at *
  grind

theorem narrative (written sinai : Nat) (prior : written < sinai) :
    ∃ x y, written ≤ x ∧ written ≤ y ∧ extendsTo «rabbi-yehudah-b-ilai» x sinai True ∧
      ¬extendsTo «rabbi-yehudah-b-ilai» y sinai True := by
  exact ⟨written, sinai, Nat.le_refl _, Nat.le_of_lt prior,
    ⟨rfl,prior,trivial⟩, fun h => Nat.lt_irrefl _ h.2.1⟩

end Talmud.NarrativePlacement
