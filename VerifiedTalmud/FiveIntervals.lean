import VerifiedTalmud.Catalog
/-! 86a:4. Compare numerical counts only. The partial intervals at the start and end in Akiva’s account are modeled in equal subdivisions. -/
namespace Talmud.FiveIntervals
open Catalog

def permitsCount (who : Person) (n : Nat) :=
  (who = «rabbi-yishmael-b-elisha» ∧ (n = 4 ∨ n = 5 ∨ n = 6)) ∨ (who = «rabbi-akiva» ∧ n = 5)

theorem intersection (n : Nat) : permitsCount «rabbi-yishmael-b-elisha» n ∧ permitsCount «rabbi-akiva» n ↔ n = 5 := by
  have h : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold permitsCount
  simp [h,Ne.symm h]
  grind

theorem compensation (unit lost added : Nat) (h : lost ≤ unit) :
    (∃ n, permitsCount «rabbi-akiva» n ∧ unit - lost + 4*unit + added = n*unit) ↔ added = lost := by
  have d : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  simp [permitsCount,d]
  omega

end Talmud.FiveIntervals
