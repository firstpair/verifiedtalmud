import VerifiedTalmud.Catalog

namespace Talmud.ManureForward
open Catalog
set_option autoImplicit false

def forward (p : Person) (t s : Nat) := p=«rabbi-yose-b-chalafta» ∧ s≤t

theorem delay (t s k : Nat) : forward «rabbi-yose-b-chalafta» (t+k) s ↔ s-t≤k := by
  unfold forward at *
  grind

theorem advance (t s k : Nat) (x : forward «rabbi-yose-b-chalafta» t s) (h : k≤t) : forward «rabbi-yose-b-chalafta» (t-k) s ↔ k≤t-s := by
  unfold forward at *
  grind

end Talmud.ManureForward
