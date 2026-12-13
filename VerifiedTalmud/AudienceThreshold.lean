import VerifiedTalmud.Catalog

namespace Talmud.AudienceThreshold
open Catalog
set_option autoImplicit false

def publicity (p : Person) (a b : Nat) := p=«rabbi-abahu» ∧ (10≤a+b)

theorem subgroups (a b : Nat) (x : publicity «rabbi-abahu» a b) (h : a<5) : 5<b ∧ publicity «rabbi-abahu» b a := by
  unfold publicity at *
  grind

theorem boundary (a b : Nat) (x : publicity «rabbi-abahu» a b) (h : b>0) : (¬publicity «rabbi-abahu» a (b-1) ↔ a+b=10) ∧ publicity «rabbi-abahu» (a+1) (b-1) := by
  unfold publicity at *
  grind

end Talmud.AudienceThreshold
