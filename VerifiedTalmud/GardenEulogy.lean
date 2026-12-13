import VerifiedTalmud.Catalog

namespace Talmud.GardenEulogy
open Catalog
set_option autoImplicit false

def garden (p : Person) (w : Prop) (a b : Nat) := p=«rabbi-shimon-b-lakish» ∧ ((w → a<b) ∧ (¬w → b<a))

theorem direction (w : Prop) (a b : Nat) (x : garden «rabbi-shimon-b-lakish» w a b) : (a<b ↔ w) ∧ a≠b := by
  unfold garden at *
  grind

theorem restoration (w v : Prop) (a b c : Nat) (x : garden «rabbi-shimon-b-lakish» w a b) (y : garden «rabbi-shimon-b-lakish» v b c) (z : a=c) : (w ↔ ¬v) := by
  unfold garden at *
  grind

end Talmud.GardenEulogy
