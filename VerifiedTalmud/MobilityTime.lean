import VerifiedTalmud.Catalog

namespace Talmud.MobilityTime
open Catalog
set_option autoImplicit false

def presume (p : Person) (c : Prop) (n : Nat) := p=«rava» ∧ (c ∨ 3≤n)

theorem exception (c : Prop) (n : Nat) : (presume «rava» c n ∧ ¬ presume «rava» False n) ↔ c ∧ n<3 := by
  unfold presume at *
  grind

theorem delay (c : Prop) (n : Nat) (x : ¬ presume «rava» c n) : presume «rava» c (n+1) ↔ n=2 := by
  unfold presume at *
  grind

end Talmud.MobilityTime
