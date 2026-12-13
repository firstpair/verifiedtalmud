import VerifiedTalmud.Catalog

namespace Talmud.DyeIsolation
open Catalog
set_option autoImplicit false

def dye (p : Person) (f t : Nat) := p=«rebbi-abba-b-rebbi-mamal» ∧ (t≤f)

theorem residue (f t k : Nat) : (dye «rebbi-abba-b-rebbi-mamal» (f+k) t ∧ ¬dye «rebbi-abba-b-rebbi-mamal» f t) ↔ f<t ∧ t-f≤k := by
  unfold dye at *
  grind

theorem repair (f t k : Nat) (x : dye «rebbi-abba-b-rebbi-mamal» f t) (a : 0<t) : (¬dye «rebbi-abba-b-rebbi-mamal» (f-k) t ↔ f-t<k) := by
  unfold dye at *
  grind

end Talmud.DyeIsolation
