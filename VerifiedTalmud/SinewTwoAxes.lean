import VerifiedTalmud.Catalog
/-! 22a:5–6. The penalty count concerns eating the sinew of a nonkosher animal. The second clause concerns benefit. -/
namespace Talmud.SinewTwoAxes
open Catalog

def counts (p : Person) := if p = «rabbi-yehudah-b-ilai» then 2 else 0
def benefit (p : Person) := p = «rabbi-yehudah-b-ilai»
theorem opposition : counts «rabbi-yehudah-b-ilai» = counts «shimon-bar-yochai» + 2 ∧ benefit «rabbi-yehudah-b-ilai» ∧ ¬ benefit «shimon-bar-yochai» := by
  have h : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [counts,benefit,h]
theorem counterexample :
    ¬ (∀ p, (p = «rabbi-yehudah-b-ilai» ∨ p = «shimon-bar-yochai») → counts p = 0 → benefit p) := by
  intro h
  have n : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  exact n (h «shimon-bar-yochai» (Or.inr rfl) (by simp [counts,n]))

end Talmud.SinewTwoAxes
