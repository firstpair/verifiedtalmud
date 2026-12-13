import VerifiedTalmud.Catalog

namespace Talmud.FoldedThreshold
open Catalog
set_option autoImplicit false

def fragment (p : Person) (n t : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ 2*t≤n ∨ p=«rabbi-akiva» ∧ False

theorem boundary (n t : Nat) : (fragment «rabbi-eliezer-b-hyrcanus» n t ∧ ¬ fragment «rabbi-akiva» n t) ↔ 2*t≤n := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold fragment at *
  grind

theorem remainder (n t k : Nat) (h : fragment «rabbi-eliezer-b-hyrcanus» n t) (m : n<2*k) : t<k ∧ k-t≥1 ∧ ¬ fragment «rabbi-akiva» n t := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold fragment at *
  grind

end Talmud.FoldedThreshold
