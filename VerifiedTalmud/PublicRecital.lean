import VerifiedTalmud.Catalog

namespace Talmud.PublicRecital
open Catalog
set_option autoImplicit false

def daily (p : Person) (m b : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (m ∧ ¬b)

theorem obstacle (m b : Prop) (h : m) : (¬daily «rabbi-shmuel-b-nahmani» m b ↔ b) := by
  unfold daily at *
  grind

theorem competing (m n b : Prop) (x : daily «rabbi-shmuel-b-nahmani» m b) (y : ¬daily «rabbi-shmuel-b-nahmani» n b) : ¬b ∧ m ∧ ¬n := by
  unfold daily at *
  grind

end Talmud.PublicRecital
