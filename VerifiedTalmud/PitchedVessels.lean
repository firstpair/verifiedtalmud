import VerifiedTalmud.Catalog

namespace Talmud.PitchedVessels
open Catalog
set_option autoImplicit false

def period (p : Person) (day night span : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ 2*span = day+night

theorem match_full_interval (d n s : Nat) (h : period «rabbi-yochanan-b-napacha» d n s) :
    (s=d ∨ s=n) ↔ d=n := by
  unfold period at h
  omega

theorem unequal (d n s : Nat) (h : period «rabbi-yochanan-b-napacha» d n s) (lt : n < d) :
    n < s ∧ s < d ∧ d-s = s-n := by
  unfold period at h
  omega

end Talmud.PitchedVessels
