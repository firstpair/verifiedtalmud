import VerifiedTalmud.Catalog

namespace Talmud.ThreadCompletion
open Catalog
set_option autoImplicit false

def weave (p : Person) (n : Nat) (b a : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((a ↔ (b ∧ 1≤n) ∨ 3≤n))

theorem distinction (n : Nat) : (weave «rabbi-eliezer-b-hyrcanus» n True True ∧ weave «rabbi-eliezer-b-hyrcanus» n False False) ↔ n=1 ∨ n=2 := by
  unfold weave at *
  grind

theorem join (n k : Nat) (x : weave «rabbi-eliezer-b-hyrcanus» n False False) : (weave «rabbi-eliezer-b-hyrcanus» (n+k) False True ↔ 3-n≤k) ∧ weave «rabbi-eliezer-b-hyrcanus» (n+1) True True := by
  unfold weave at *
  grind

end Talmud.ThreadCompletion
