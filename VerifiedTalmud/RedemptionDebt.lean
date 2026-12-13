import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 51b:10. Reish Lakish’s analogy concerns an unpaid obligation surviving death after thirty days.
MODEL: Compare the established post-thirty duty with payment already made. Leave day thirty undecided.
-/
namespace Talmud.RedemptionDebt
open Catalog

def test (v : Person) (day : Nat) (paid : Prop) := v=«rabbi-shimon-b-lakish» ∧ 30<day ∧ ¬paid

theorem intervene (d n : Nat) (p : Prop) :
    (¬test «rabbi-shimon-b-lakish» d p ∧ test «rabbi-shimon-b-lakish» (d+n) p) ↔ d≤30 ∧ 30<d+n ∧ ¬p := by
  simp [test] at * <;> grind

theorem infer (d p : Prop) (n : Nat) (h : 30<n) :
    (test «rabbi-shimon-b-lakish» n d ↔ test «rabbi-shimon-b-lakish» n p) ↔ (d ↔ p) := by
  simp [test] at * <;> grind

end Talmud.RedemptionDebt
