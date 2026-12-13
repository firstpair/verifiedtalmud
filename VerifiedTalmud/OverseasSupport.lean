import VerifiedTalmud.Catalog
/-! 107a:1–2. DISTINCTION Court support on a husband’s departure abroad. Count completed months. A report of death is a separate ground. -/
namespace Talmud.OverseasSupport
open Catalog

def support (p : Person) (months : Nat) (death : Bool) :=
  death = true ∨ (p = «rav» ∧ 3 ≤ months)

theorem disagreement (n : Nat) (d : Bool) :
    (support «rav» n d ∧ ¬ support «shmuel-(amora)» n d) ↔ d = false ∧ 3 ≤ n := by
  cases d <;> simp [support,show «shmuel-(amora)» ≠ «rav» by decide]

theorem infer (n : Nat) (d : Bool) (h : 3 ≤ n) :
    (support «rav» n d ↔ support «shmuel-(amora)» n d) ↔ d = true := by
  simp [support,h,show «shmuel-(amora)» ≠ «rav» by decide]

end Talmud.OverseasSupport
