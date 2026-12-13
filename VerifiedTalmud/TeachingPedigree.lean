import VerifiedTalmud.Catalog

namespace Talmud.TeachingPedigree
open Catalog
set_option autoImplicit false

def memory (p : Person) (a b : Nat) := p=«hillel» ∧ (a<b ∧ b≤a+14)

theorem gap (a b : Nat) (x : memory «hillel» a b) : b-a≤14 ∧ (b-a=14 ↔ b=a+14) := by
  unfold memory at *
  grind

theorem window (a b c : Nat) (x : memory «hillel» a b) (y : a≤c) (z : c<b) : 0<b-c ∧ b≤c+14 ∧ (b=c+14 → c=a) := by
  unfold memory at *
  grind

end Talmud.TeachingPedigree
