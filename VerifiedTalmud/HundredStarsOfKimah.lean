import VerifiedTalmud.Catalog
/-! 58b:14. Take Shmuel’s round figure as exactly one hundred for a hypothetical division. A true flag denotes the tradition that the stars are gathered and a false flag that they are scattered. -/
namespace Talmud.HundredStarsOfKimah
open Catalog

def words : List String := ["מאי", "כימה", "אמר", "שמואל", "כמאה", "ככבי", "אמרי", "לה", "דמכנפי", "ואמרי", "לה", "דמבדרן"]

abbrev gathered (v : Bool) := v

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 2 = ["כמאה", "ככבי"]) ∧
    (a + b = 100 → 50 ≤ a ∨ 50 ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 6 = ["אמרי", "לה", "דמכנפי", "ואמרי", "לה", "דמבדרן"]) ∧
    (gathered a ≠ gathered b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HundredStarsOfKimah
