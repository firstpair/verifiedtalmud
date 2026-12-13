import VerifiedTalmud.Catalog
/-! SOURCE Ketubot 112a:7–9. MODELING Take the list as age order, as in the argument, and assume construction respects seniority. This is an objection to a literal seven-year reading, not a dating of either city. -/
namespace Talmud.HamOrder
open Catalog

def sons : List String := ["ובני", "חם", "כוש", "ומצרים", "ופוט", "וכנען"]

def position (father son : Person) (n : Nat) :=
  father = «ham» ∧ (son = «kush» ∧ n = 1 ∨ son = «phut» ∧ n = 3 ∨ son = «canaan» ∧ n = 4)
theorem younger (n : Nat) (h : position «ham» «canaan» n) : 2 < n := by
  simp [position,show «canaan» ≠ «kush» by decide,show «canaan» ≠ «phut» by decide] at h
  omega
theorem sevenYears (n : Nat) (h : position «ham» «canaan» n) (built : Nat → Nat)
    (seniority : ∀ i j, i < j → built i ≤ built j) :
    built n + 7 ≠ built 2 := by
  have k := seniority 2 n (younger n h)
  omega
theorem listOrder : sons = ["ובני","חם","כוש","ומצרים","ופוט","וכנען"] ∧
    position «ham» «kush» 1 ∧ position «ham» «phut» 3 ∧ position «ham» «canaan» 4 := by unfold position; decide

end Talmud.HamOrder
