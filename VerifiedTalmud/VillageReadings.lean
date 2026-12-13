import VerifiedTalmud.Catalog

namespace Talmud.VillageReadings
open Catalog
set_option autoImplicit false

def schedule (p : Person) (d : Nat) (r c w : Prop) := p=«ezra» ∧ ((c ↔ d=2 ∨ d=5) ∧ (r ↔ c ∨ d=7) ∧ (w ↔ d=5))

theorem court (d : Nat) (r c w : Prop) (x : schedule «ezra» d r c w) : (r ∧ ¬c ↔ d=7) ∧ (w → r ∧ c) := by
  unfold schedule at *
  grind

theorem weekday (d : Nat) (r c w : Prop) (x : schedule «ezra» d r c w) : (r ∧ ¬w ∧ d<7 ↔ d=2) ∧ (c ∧ w ↔ d=5) := by
  unfold schedule at *
  grind

end Talmud.VillageReadings
