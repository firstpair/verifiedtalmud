import VerifiedTalmud.Catalog

namespace Talmud.UnintendedFall
open Catalog
set_option autoImplicit false

def award (speaker : Person) (d p m l h t : Nat) := speaker=«rabbah-b-nachmani» ∧ (h=0 ∧ t=d+p+m+l)

theorem omitted (d p m l h t : Nat) (x : award «rabbah-b-nachmani» d p m l h t) : t-d=p+m+l ∧ h≤d := by
  unfold award at *
  grind

theorem change (d p m l h t k : Nat) (x : award «rabbah-b-nachmani» d p m l h t) : award «rabbah-b-nachmani» d p m (l+k) h (t+k) ∧ (award «rabbah-b-nachmani» d p m l (h+k) t ↔ k=0) := by
  unfold award at *
  grind

end Talmud.UnintendedFall
