import VerifiedTalmud.Catalog

namespace Talmud.WinepressDilution
open Catalog
set_option autoImplicit false

def counts (p : Person) (h c m a b : Nat) := p=«rabbi-meir» ∧ (m=0 ∧ a=h ∧ b=h+c)

theorem agreement (h c m a b : Nat) (x : counts «rabbi-meir» h c m a b) : (a=m ↔ h=0) ∧ (a=b ↔ c=0) := by
  unfold counts at *
  grind

theorem mixed (h c m a b : Nat) (x : counts «rabbi-meir» h c m a b) : (m<a ∧ a<b ↔ h>0 ∧ c>0) ∧ (a-m=b-a ↔ h=c) := by
  unfold counts at *
  grind

end Talmud.WinepressDilution
