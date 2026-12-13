import VerifiedTalmud.Catalog

namespace Talmud.PairedSharpening
open Catalog
set_option autoImplicit false

def credit (p : Person) (a b : Prop) (n : Nat) := p=«rabbi-ammi» ∧ ((a ∧ b ∧ n=3) ∨ (¬(a ∧ b) ∧ n=2))

theorem reciprocal (a b : Prop) (n : Nat) (x : credit «rabbi-ammi» a b n) : credit «rabbi-ammi» b a n ∧ (3≤n ↔ a ∧ b) := by
  unfold credit at *
  grind

theorem oneWay (a : Prop) (n : Nat) (x : credit «rabbi-ammi» a False n) : n<3 ∧ (credit «rabbi-ammi» a True 3 ↔ a) := by
  unfold credit at *
  grind

end Talmud.PairedSharpening
