import VerifiedTalmud.Catalog

namespace Talmud.FixedMarker
open Catalog
set_option autoImplicit false

def mark (p : Person) (f c : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (f ∧ c)

theorem displacement (f c : Prop) (h : mark «rabbi-shmuel-b-nahmani» f c) (m : Prop) (k : m → ¬f) : c ∧ ¬m := by
  unfold mark at *
  grind

theorem nearby (f c : Prop) (h : ¬mark «rabbi-shmuel-b-nahmani» f c) (k : f) : ¬c ∧ mark «rabbi-shmuel-b-nahmani» f True := by
  unfold mark at *
  grind

end Talmud.FixedMarker
