import VerifiedTalmud.Catalog

namespace Talmud.HyenaReferents
open Catalog
set_option autoImplicit false

def sharedGloss (p : Person) (b n a c : Nat) := p=«rav-yosef-b-chiyya» ∧ (b=n ∧ n=a ∧ c=a)

theorem unqualified (b n a c : Nat) (x : sharedGloss «rav-yosef-b-chiyya» b n a c) (newCase : b≠c) : False := by
  unfold sharedGloss at *
  grind

theorem separation (b n a c : Nat) (s t : Prop) (x : sharedGloss «rav-yosef-b-chiyya» b n a c) : ((b,s) ≠ (c,t)) ↔ (s ↔ ¬t) := by
  unfold sharedGloss at *
  grind

end Talmud.HyenaReferents
