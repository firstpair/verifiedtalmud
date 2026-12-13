import VerifiedTalmud.Catalog

namespace Talmud.ThreadQuantity
open Catalog
set_option autoImplicit false

def weave (p : Person) (a : Prop) (n : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (3≤n ∨ (a ∧ 1≤n))

theorem gap (n : Nat) : (weave «rabbi-eliezer-b-hyrcanus» True n ∧ ¬ weave «rabbi-eliezer-b-hyrcanus» False n) ↔ n=1 ∨ n=2 := by
  unfold weave at *
  grind

theorem combine (a b : Nat) (x : ¬ weave «rabbi-eliezer-b-hyrcanus» False a) (y : ¬ weave «rabbi-eliezer-b-hyrcanus» False b) : weave «rabbi-eliezer-b-hyrcanus» False (a+b) ↔ a>0 ∧ b>0 ∧ (a=2 ∨ b=2) := by
  unfold weave at *
  grind

end Talmud.ThreadQuantity
