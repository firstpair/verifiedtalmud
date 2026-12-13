import VerifiedTalmud.Catalog

namespace Talmud.BereavedQuorum
open Catalog
set_option autoImplicit false

def analogy (p : Person) (w b : Nat) (a : Prop) := p=«rabbi-yirmeyah» ∧ ((a → 7≤w ∧ 7≤b))

theorem objection (w b : Nat) (a : Prop) (x : analogy «rabbi-yirmeyah» w b a) (h : b=1) : ¬a ∧ ¬analogy «rabbi-yirmeyah» w b True := by
  unfold analogy at *
  grind

theorem distinction (w : Nat) (x : 7≤w) : analogy «rabbi-yirmeyah» w 1 False ∧ ¬analogy «rabbi-yirmeyah» w 1 True ∧ analogy «rabbi-yirmeyah» w 7 True := by
  unfold analogy at *
  grind

end Talmud.BereavedQuorum
