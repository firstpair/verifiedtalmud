import VerifiedTalmud.Catalog
/-! 30a:6. Consumption of foods of degrees one to three in relation to sacred food only. -/
namespace Talmud.ThirdDegreeFoods
open Catalog

def outcome (p : Person) (food : Nat) := if p = «rabbi-yehoshua-b-hananyah» then 2 else food

theorem overlap (d : Nat) : outcome «rabbi-eliezer-b-hyrcanus» d = outcome «rabbi-yehoshua-b-hananyah» d ↔ d = 2 := by
  have n : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  simp [outcome,n]

theorem direction (d : Nat) (h : 1 ≤ d) (k : d ≤ 3) :
    (outcome «rabbi-eliezer-b-hyrcanus» d < outcome «rabbi-yehoshua-b-hananyah» d ↔ d = 1) ∧ (outcome «rabbi-yehoshua-b-hananyah» d < outcome «rabbi-eliezer-b-hyrcanus» d ↔ d = 3) := by
  have n : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  simp [outcome,n]
  omega

end Talmud.ThirdDegreeFoods
