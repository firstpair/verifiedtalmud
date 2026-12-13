import VerifiedTalmud.Catalog

namespace Talmud.HolidayDough
open Catalog

/- SOURCE: Jerusalem Pesachim 3:3:2.
MODELING: Separate the timing of separation within preparation from whether preparation began before the holiday. Use ordered stage indices. Only the impure dough interpretation is attributed to Samuel.
The two similarly named catalog entries for Samuel brother of Berekhiah are not counted as distinct authorities. -/

def lateRule (start finish stage : Nat) := start ≤ finish ∧ stage = finish
def reform (pure : Prop) (start finish stage : Nat) :=
  start ≤ finish ∧ ((pure ∧ stage = start) ∨ (¬ pure ∧ stage = finish))
def samuel (who : Person) (start finish stage : Nat) :=
  who = «rebbi-samuel-the-brother-of-rebbi-berekhiah» ∧ lateRule start finish stage

theorem impure (a b x : Nat) :
    reform False a b x ↔ samuel «rebbi-samuel-the-brother-of-rebbi-berekhiah» a b x := by
  simp [reform,samuel,lateRule]

theorem identify (a b x : Nat) (h : a < b) (p : Prop) (r : reform p a b x) :
    (samuel «rebbi-samuel-the-brother-of-rebbi-berekhiah» a b x ↔ ¬ p) ∧
    (x = a ↔ p) := by
  simp only [samuel, lateRule,true_and]
  rcases r with ⟨hab,⟨hp,e⟩ | ⟨hp,e⟩⟩
  · simp [hp,e,Nat.ne_of_lt h]
  · simp [hp,e,hab,(Nat.ne_of_lt h).symm]

theorem indistinguishable (t x : Nat) (p : Prop) :
    reform p t t x ↔ samuel «rebbi-samuel-the-brother-of-rebbi-berekhiah» t t x := by
  by_cases h : p <;> simp [samuel,lateRule,reform,h]

end Talmud.HolidayDough
