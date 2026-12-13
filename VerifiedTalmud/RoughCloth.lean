import VerifiedTalmud.Catalog

namespace Talmud.RoughCloth
open Catalog
set_option autoImplicit false

def cost (p : Person) (b n : Nat) := p=«rav-pappa» ∧ (n≤b)

theorem remaining (b n : Nat) (x : cost «rav-pappa» b n) : b-n+n=b ∧ (¬cost «rav-pappa» b (n+1) ↔ b=n) := by
  unfold cost at *
  grind

theorem saving (b n k : Nat) (x : cost «rav-pappa» b n) (y : ¬cost «rav-pappa» b (n+k)) : 0<k ∧ b-n<k := by
  unfold cost at *
  grind

end Talmud.RoughCloth
