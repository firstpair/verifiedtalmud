import VerifiedTalmud.Catalog

namespace Talmud.ProjectionCount
open Catalog

/- SOURCE: Eruvin 78a:3–4.
MODELING: Use only Rabba bar Avuh’s two specified wall heights, as reported by Nahman. Count projections. At twenty apply Hisda’s extra requirement of a staggered pair. Assume feasible placement otherwise. -/

def possible (p : Person) (twenty : Bool) (n : Nat) (staggered : Prop) :=
  (if twenty then 2 else 1) ≤ n ∧ (p=«rav-chisda» → twenty=true → staggered)

theorem gap (b : Bool) (n : Nat) (s : Prop) : (possible «rabbah-b-avuha» b n s ∧ ¬possible «rav-chisda» b n s) ↔ b=true ∧ 2≤n ∧ ¬s := by
  have h : «rabbah-b-avuha» ≠ «rav-chisda» := by decide
  cases b <;> simp [possible,h] <;> grind

theorem raiseWall (n : Nat) (s : Prop) : (possible «rav-chisda» false n s ∧ ¬possible «rav-chisda» true n s) ↔ n=1 ∨ (2≤n ∧ ¬s) := by
  simp [possible] <;> grind

end Talmud.ProjectionCount
