import VerifiedTalmud.Catalog

namespace Talmud.EggDevotion
open Catalog
set_option autoImplicit false

def valuation (p : Person) (o c j k : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (j=o ∧ k=c)

theorem difference (o c j k : Nat) (x : valuation «rabbi-yochanan-b-napacha» o c j k) : (j=k ↔ o=c) ∧ (k>j ↔ c>o) := by
  unfold valuation at *
  grind

theorem change (o c j k a : Nat) (x : valuation «rabbi-yochanan-b-napacha» o c j k) : valuation «rabbi-yochanan-b-napacha» o (c+a) j (k+a) ∧ (valuation «rabbi-yochanan-b-napacha» o (c+a) j k ↔ a=0) := by
  unfold valuation at *
  grind

end Talmud.EggDevotion
