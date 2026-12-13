import VerifiedTalmud.Catalog

namespace Talmud.DualClassification
open Catalog
set_option autoImplicit false

def split (p : Person) (e c : Nat) := p=«rabbi-chiyya» ∧ (e=2 ∧ c=3)

theorem substitute (e c : Nat) (x : split «rabbi-chiyya» e c) : (e+1)+(c-1)=e+c ∧ ¬split «rabbi-chiyya» (e+1) (c-1) := by
  unfold split at *
  grind

theorem repair (a b : Nat) : split «rabbi-chiyya» (2+a) (2+b) ↔ a=0 ∧ b=1 := by
  unfold split at *
  grind

end Talmud.DualClassification
