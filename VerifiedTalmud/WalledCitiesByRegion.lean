import VerifiedTalmud.Catalog
/-! 32b:1. Count one in Galilee, one across the Jordan and three in Judea. Use the same counts. This compares the list only, not the number of walled cities. -/
namespace Talmud.WalledCitiesByRegion
open Catalog

def words : List String := ["אמר", "אביי", "הכי", "קאמר", "עד", "גמלא", "בגליל", "עד", "גדוד", "בעבר", "הירדן", "וחדיד", "ואונו", "וירושלים", "ביהודה"]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (g t j : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 7 = ["עד", "גמלא", "בגליל", "עד", "גדוד", "בעבר", "הירדן"]) ∧
    (g = 1 → t = 1 → j = 3 → g + t + j = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g t j : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 4 = ["וחדיד", "ואונו", "וירושלים", "ביהודה"]) ∧
    (g = 1 → t = 1 → j = 3 → g + t < j) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WalledCitiesByRegion
