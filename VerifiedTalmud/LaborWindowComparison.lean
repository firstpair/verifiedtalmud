import VerifiedTalmud.Catalog

namespace Talmud.LaborWindowComparison
open Catalog
set_option autoImplicit false

def period (p : Person) (d : Nat) := p=«rabbi-meir» ∧ (d=40 ∨ d=50) ∨ p=«rabbi-yose-b-chalafta» ∧ d≤14

theorem separation (d : Nat) (h : period «rabbi-meir» d) : ¬period «rabbi-yose-b-chalafta» d ∧ 26≤d-14 ∧ d-14≤36 := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold period at *
  grind

theorem difference (d e : Nat) (x : period «rabbi-meir» d) (y : period «rabbi-meir» e) (h : d<e) : period «rabbi-yose-b-chalafta» (e-d) ∧ ¬period «rabbi-yose-b-chalafta» (d-(e-d)) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold period at *
  grind

end Talmud.LaborWindowComparison
