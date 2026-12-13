import VerifiedTalmud.Catalog

namespace Talmud.ConditionalWitness
open Catalog
set_option autoImplicit false

def support (p : Person) (n : Nat) := if p=«rav-pappa» then 2 else 2-n

theorem divide (n : Nat) (_x : n≤2) : (support «rav-pappa» n=2 ∧ support «rav-huna-b-r-yehoshua» n=1) ↔ n=1 := by
  have h : «rav-huna-b-r-yehoshua» ≠ «rav-pappa» := by decide
  simp [support,h]
  omega

theorem difference (n : Nat) (x : n≤2) : support «rav-pappa» n-support «rav-huna-b-r-yehoshua» n=n := by
  have h : «rav-huna-b-r-yehoshua» ≠ «rav-pappa» := by decide
  simp [support,h]
  omega

end Talmud.ConditionalWitness
