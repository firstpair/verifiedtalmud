import VerifiedTalmud.Catalog
/-! 63a:15. Compare the exact two words introduced by the inclusion with the subject of the question. Report the transmitted name alone without identifying a modern species. -/
namespace Talmud.AbayesNameForBarHireya
open Catalog

def words : List String := ["ת\"ר", "הנץ", "זה", "הנץ", "למינהו", "להביא", "את", "בר", "חיריא", "מאי", "בר", "חיריא", "אמר", "אביי", "שורינקא"]

abbrev included := (words.drop 7).take 2
abbrev queried := (words.drop 10).take 2

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 5 = ["למינהו", "להביא", "את", "בר", "חיריא"] ∧
     (words.drop 9).take 3 = ["מאי", "בר", "חיריא"]) ∧
    (included = queried ∧ queried = ["בר","חיריא"] ∧ queried ≠ [words[1]!]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 12).take 3 = ["אמר", "אביי", "שורינקא"]) ∧
    (words.getLast? = some "שורינקא" ∧ words[14]! ∉ queried) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayesNameForBarHireya
