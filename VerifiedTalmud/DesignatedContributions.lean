import VerifiedTalmud.Catalog

namespace Talmud.DesignatedContributions
open Catalog
set_option autoImplicit false

def funds (p : Person) (a s b x y z : Nat) := p=«rav-yosef-b-chiyya» ∧ (x≤a ∧ y≤s ∧ z≤b)

theorem exhaust (a s b x y z : Nat) (h : funds «rav-yosef-b-chiyya» a s b x y z) (e : a+s+b=x+y+z) : a=x ∧ s=y ∧ b=z := by
  unfold funds at *
  grind

theorem transfer (a s b x y z : Nat) (h : funds «rav-yosef-b-chiyya» a s b x y z) (e : a+s+b=x+y+z) (u : 0<x) : ¬funds «rav-yosef-b-chiyya» a s b (x-1) (y+1) z := by
  unfold funds at *
  grind

end Talmud.DesignatedContributions
