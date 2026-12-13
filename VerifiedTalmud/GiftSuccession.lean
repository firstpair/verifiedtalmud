import VerifiedTalmud.Catalog

namespace Talmud.GiftSuccession
open Catalog
set_option autoImplicit false

def gift (a d : Nat) (h : Prop) := (a≠d ∧ (h ↔ a<d))

theorem revertGift (a d : Nat) (x : gift a d False) : d<a ∧ ¬gift d a False := by
  unfold gift at *
  grind

theorem delay (a d k : Nat) (x : gift a d True) : (gift (a+k) d False ↔ d-a<k) ∧ (gift (a+k) d True ↔ k<d-a) := by
  unfold gift at *
  grind

end Talmud.GiftSuccession
