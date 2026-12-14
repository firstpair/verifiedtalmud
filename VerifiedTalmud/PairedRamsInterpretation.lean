import VerifiedTalmud.Catalog

namespace Talmud.PairedRamsInterpretation
open Catalog
set_option autoImplicit false

def paired (p : Person) (n g : Nat) := p=«rav-huna» ∧ (n=g+g)

theorem merge (n g m h : Nat) (x : paired «rav-huna» n g) (y : paired «rav-huna» m h) : paired «rav-huna» (n+m) (g+h) ∧ (n=m ↔ g=h) := by
  unfold paired at *
  grind

theorem odd (n g : Nat) (x : paired «rav-huna» n g) (k : Nat) : ¬paired «rav-huna» (n+1) k := by
  unfold paired at *
  grind

end Talmud.PairedRamsInterpretation
