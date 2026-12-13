import VerifiedTalmud.Catalog

namespace Talmud.AdarCeiling
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:1:3.
MODELING: Read Nathan’s entire month literally first, then apply Ḥelbo’s ceiling. Compare with the restricted meal dates stated at this stage of the argument. No calendar ruling is inferred. -/

def month (p : Person) (last day : Nat) :=
  p = «rabbi-natan-habavli» ∧ 1 ≤ day ∧ day ≤ last
def limited (p : Person) (last day : Nat) :=
  p = «rabbi-helbo» ∧ month «rabbi-natan-habavli» last day ∧ day ≤ 15

theorem excluded (n d : Nat) :
    (month «rabbi-natan-habavli» n d ∧ ¬ limited «rabbi-helbo» n d) ↔
      15 < d ∧ d ≤ n := by
  simp [month,limited]
  <;> omega

theorem earlier (n d : Nat) (h : 15 ≤ n) :
    (limited «rabbi-helbo» n d ∧ ¬ (d = 14 ∨ d = 15)) ↔ 1 ≤ d ∧ d < 14 := by
  simp [month,limited]
  <;> omega

theorem lastIndependent (m n d : Nat) (a : 15 ≤ m) (b : 15 ≤ n) :
    limited «rabbi-helbo» m d ↔ limited «rabbi-helbo» n d := by
  simp [limited,month]
  <;> omega

end Talmud.AdarCeiling
