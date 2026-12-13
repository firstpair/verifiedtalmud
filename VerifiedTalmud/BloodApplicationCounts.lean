import VerifiedTalmud.Catalog
/-! 28b:15–18. DISPUTE two prescribed counts and one mixed application. MODELING compare excess and shortfall without treating either as an agreed violation. -/
namespace Talmud.BloodApplicationCounts
open Catalog

def choice (p : Person) (one four : Nat) := if p = «rabbi-eliezer-b-hyrcanus» then four else one

def deviation (k low high : Nat) := (k-low)+(high-k)

theorem interior (a b k : Nat) (h : a ≤ k) (j : k ≤ b) : deviation k a b = b-a := by
  unfold deviation
  omega

theorem equalCost (a b : Nat) :
    deviation (choice «rabbi-eliezer-b-hyrcanus» a b) a b = deviation (choice «rabbi-yehoshua-b-hananyah» a b) a b := by
  have n : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  simp [choice,n,deviation]

theorem direction : choice «rabbi-eliezer-b-hyrcanus» 1 4 - 1 = 3 ∧ 4 - choice «rabbi-yehoshua-b-hananyah» 1 4 = 3 := by decide

theorem incompatible (k : Nat) : ¬ (k ≤ choice «rabbi-yehoshua-b-hananyah» 1 4 ∧ choice «rabbi-eliezer-b-hyrcanus» 1 4 ≤ k) := by
  have n : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  simp [choice,n]
  omega

end Talmud.BloodApplicationCounts
