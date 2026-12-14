import VerifiedTalmud.Catalog

namespace Talmud.AccompanyingBlood
open Catalog
set_option autoImplicit false

def rulings (p : Person) (b r y : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((r ↔ b) ∧ y)

theorem separate (b r y : Prop) (x : rulings «rabbi-yehudah-b-ilai» b r y) : (r≠y ↔ ¬b) ∧ (r → y) := by
  unfold rulings at *
  grind

theorem comparison (b r y c u : Prop) (x : rulings «rabbi-yehudah-b-ilai» b r y) (k : rulings «rabbi-yehudah-b-ilai» (¬b) c u) : (y ↔ u) ∧ (r ↔ ¬c) := by
  unfold rulings at *
  grind

end Talmud.AccompanyingBlood
