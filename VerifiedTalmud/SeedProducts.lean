import VerifiedTalmud.Catalog

namespace Talmud.SeedProducts
open Catalog
set_option autoImplicit false

def reading (p : Person) (r m : Prop) := p=«rabbi-shimon-b-lakish» ∧ r ∧ m

theorem distinct (r m : Prop) : r ∧ ¬reading «rabbi-shimon-b-lakish» r m ↔ r ∧ ¬m := by
  unfold reading at *
  grind

theorem necessary (r m : Prop) (x : reading «rabbi-shimon-b-lakish» r m) : r ∧ ¬reading «rabbi-shimon-b-lakish» r False ∧ ¬reading «rabbi-shimon-b-lakish» False m := by
  unfold reading at *
  grind

end Talmud.SeedProducts
