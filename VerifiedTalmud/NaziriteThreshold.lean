import VerifiedTalmud.Catalog

namespace Talmud.NaziriteThreshold
open Catalog
set_option autoImplicit false

def reading (p : Person) (a : Prop) (n q : Nat) := p=«rav-ashi» ∧ (a ∧ 0<n ∨ ¬a ∧ q≤n)

theorem gap (n q : Nat) : (reading «rav-ashi» True n q ∧ ¬reading «rav-ashi» False n q) ↔ 0<n ∧ n<q := by
  unfold reading at *
  grind

theorem first (q : Nat) (x : 0<q) : (reading «rav-ashi» True 1 q ↔ reading «rav-ashi» False 1 q) ↔ q=1 := by
  unfold reading at *
  grind

end Talmud.NaziriteThreshold
