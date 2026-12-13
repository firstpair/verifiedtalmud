import VerifiedTalmud.Catalog
/-! 3b:7–8. DISTINCTION In the initial daily schedule reported in Rav’s name, count the hours from one. Separate playing with creatures from deriding them. -/
namespace Talmud.DayOfLeviathan
open Catalog

def slot (p : Person) (hour : Nat) := p = «rav» ∧ 9 < hour ∧ hour ≤ 12
def permittedReading (p : Person) (withThem special : Bool) :=
  p = «rav-nahman-b-yitzhak» ∧ (withThem = true ∨ special = true)

theorem fourth (n : Nat) : slot «rav» n ↔ n = 10 ∨ n = 11 ∨ n = 12 := by
  simp [slot]; omega

theorem ordinary (n : Nat) (w : Bool) :
    (slot «rav» n ∧ permittedReading «rav-nahman-b-yitzhak» w false) ↔
    w = true ∧ 10 ≤ n ∧ n ≤ 12 := by
  simp [slot,permittedReading]; grind

end Talmud.DayOfLeviathan
