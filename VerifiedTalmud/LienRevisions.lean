import VerifiedTalmud.Catalog

namespace Talmud.LienRevisions
open Catalog
set_option autoImplicit false

def split (p : Person) (t a b : Nat) := p=«rav-huna» ∧ (a+b=t ∧ a=b)

theorem contrast (t a b : Nat) (h : split «rav-huna» t a b) (x : t>0) : a<t ∧ 0<b := by
  unfold split at *
  grind

theorem gain (t a : Nat) (h : split «rav-huna» t a a) (g : Nat) : split «rav-huna» (t+g) (a+g) a ↔ g=0 := by
  unfold split at *
  grind

end Talmud.LienRevisions
