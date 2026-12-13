import VerifiedTalmud.Catalog

namespace Talmud.PropheticChannel
open Catalog
set_option autoImplicit false

def inquiry (p : Person) (u z q : Prop) := p=«rabbah-bar-shmuel» ∧ ((q ↔ u ∨ z))

theorem alternative (u q : Prop) (x : inquiry «rabbah-bar-shmuel» u True q) : q ∧ inquiry «rabbah-bar-shmuel» (¬u) True q := by
  unfold inquiry at *
  grind

theorem exclusion (u z q : Prop) (x : inquiry «rabbah-bar-shmuel» u z q) : (q ∧ ¬z ↔ u ∧ ¬z) ∧ (q ∧ ¬u ↔ z ∧ ¬u) := by
  unfold inquiry at *
  grind

end Talmud.PropheticChannel
