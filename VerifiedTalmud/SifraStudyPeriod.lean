import VerifiedTalmud.Catalog

namespace Talmud.SifraStudyPeriod
open Catalog

/- SOURCE: Yevamot 72b:7.
MODELING: Following the English identification of Yohanan as the learner, compare reported durations of three days and three months. Each month is conditionally 29 or 30 days. No starting dates or overlap are assumed. -/

def months (p : Person) (a : Nat) (b : Nat) (c : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (29≤a ∧ a≤30 ∧ 29≤b ∧ b≤30 ∧ 29≤c ∧ c≤30)

theorem criterion (a : Nat) (b : Nat) (c : Nat) (h : months «rabbi-yochanan-b-napacha» a b c) : 84≤a+b+c-3 ∧ a+b+c-3≤87 := by
  unfold months at *
  grind

theorem consequence (a : Nat) (b : Nat) (c : Nat) (h : months «rabbi-yochanan-b-napacha» a b c) : a+b+c=90 ↔ a=30 ∧ b=30 ∧ c=30 := by
  unfold months at *
  grind

end Talmud.SifraStudyPeriod
