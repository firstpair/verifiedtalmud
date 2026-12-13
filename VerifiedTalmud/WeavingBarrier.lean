import VerifiedTalmud.Catalog

namespace Talmud.WeavingBarrier
open Catalog
set_option autoImplicit false

def weave (p : Person) (n : Nat) (b : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((b ∧ 1≤n) ∨ 3≤n)

theorem contrast (n : Nat) : (weave «rabbi-eliezer-b-hyrcanus» n True ∧ ¬weave «rabbi-eliezer-b-hyrcanus» n False) ↔ n=1 ∨ n=2 := by
  unfold weave at *
  grind

theorem growth (n k : Nat) (b : Prop) (h : ¬weave «rabbi-eliezer-b-hyrcanus» n b) (g : weave «rabbi-eliezer-b-hyrcanus» (n+k) b) : 0<k ∧ (b → n=0) ∧ (¬b → 3-n≤k) := by
  unfold weave at *
  grind

end Talmud.WeavingBarrier
