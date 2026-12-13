import VerifiedTalmud.Catalog
/-! 5:1:4. NUMBER Tanhuma compares the numerical value of the term with two equal counts. Use ordinary letter values, including final mem. -/
namespace Talmud.SpellCount
open Catalog

def sum := 5 + 40 + 1 + 200 + 200 + 10 + 40
def reading (p : Person) (a b : Nat) := p = «rabbi-tanhuma-b-abba» ∧ a = b ∧ a+b = sum

theorem solution (a b : Nat) : reading «rabbi-tanhuma-b-abba» a b ↔ a = 248 ∧ b = 248 := by
  simp [reading,sum]; omega

theorem unit (a b : Nat) (h : reading «rabbi-tanhuma-b-abba» a b) : a < sum ∧ sum - a = b := by
  rw [solution] at h; unfold sum; omega

end Talmud.SpellCount
