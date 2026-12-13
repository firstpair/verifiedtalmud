import VerifiedTalmud.Catalog
/-! 101b:6. An identification within this particular teaching only. Do not merge biographical records or identify the prophet Micah. -/
namespace Talmud.ShevaEpithets
open Catalog

def listed : List String := ["הוא", "נבט", "הוא", "מיכה", "הוא", "שבע", "בן", "בכרי"]
def finalAnswer : List String := ["שבע", "בן", "בכרי", "שמו"]

def nameOf (p : Person) := if p = «nevat» then «sheva-the-son-of-bichri» else p

theorem identification (p : Person) : nameOf p = «sheva-the-son-of-bichri» ↔ p = «nevat» ∨ p = «sheva-the-son-of-bichri» := by
  unfold nameOf
  split <;> grind

theorem stable (p : Person) : nameOf (nameOf p) = nameOf p := by
  have n : «sheva-the-son-of-bichri» ≠ «nevat» := by decide
  by_cases h : p = «nevat» <;> simp [nameOf,h,n]

theorem repeatedName : listed.drop 5 = finalAnswer.take 3 := by decide

end Talmud.ShevaEpithets
