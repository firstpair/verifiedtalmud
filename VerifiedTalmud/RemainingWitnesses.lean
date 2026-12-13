import VerifiedTalmud.Catalog

namespace Talmud.RemainingWitnesses
open Catalog
set_option autoImplicit false

def stands (p : Person) (c : Prop) (n : Nat) := p=«rabbi-yose-b-chalafta» ∧ (¬c ∧ n≥2)

theorem minimum (c : Prop) (n : Nat) (h : stands «rabbi-yose-b-chalafta» c n) (k : ¬stands «rabbi-yose-b-chalafta» c (n-1)) : ¬c ∧ n=2 := by
  unfold stands at *
  grind

theorem large (n : Nat) (h : n≥2) : stands «rabbi-yose-b-chalafta» False n ∧ ¬stands «rabbi-yose-b-chalafta» True (n+1) := by
  unfold stands at *
  grind

end Talmud.RemainingWitnesses
