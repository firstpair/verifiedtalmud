import VerifiedTalmud.Catalog

namespace Talmud.AdarGap
open Catalog

/- SOURCE: Taanit 18a:1–5.
MODELING: Model Abaye’s full-month resolution and Ashi’s two-sided case for a short Adar. Number Nisan one consecutively as the day after the last day of Adar. Track the calendar geometry separately from the fast and eulogy rules. -/

def betweenDays (p : Person) (length d : Nat) :=
 p=«rav-ashi» ∧ 28+1=d ∧ d+1=length+1
def extra (p : Person) (length d : Nat) :=
 p=abaye ∧ d=length ∧ d=30 ∧ d≠28+1

theorem sandwich (n d : Nat) : betweenDays «rav-ashi» n d ↔ n=29 ∧ d=29 := by
  unfold betweenDays; grind

theorem different (n : Nat) (h : n=29 ∨ n=30) : betweenDays «rav-ashi» n n ↔ ¬extra abaye n n := by
  unfold betweenDays extra at *
  grind

end Talmud.AdarGap
