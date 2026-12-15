import VerifiedTalmud.Catalog
/-! 39b:14. The first name is the prophet and the second the people addressed in the verse. The question uses the shorter spelling of Obadiah while retaining the same designation of Edom. -/
namespace Talmud.ObadiahAndTheObjectOfTheVision
open Catalog

def words : List String := ["(עובדיה", "א,", "א)", "חזון", "עובדיהו", "כה", "אמר", "ה'", "אלהים", "לאדום", "וגו'", "מאי", "שנא", "עובדיה", "לאדום"]

abbrev roles64 := («obadiah»,«edom»)
abbrev tail64 := words.drop (words.idxOf "מאי")

def inPassage (p : Person) : Bool :=
  if p = «obadiah» then decide ((words.drop 4).take 1 = ["עובדיהו"]) else
  if p = «edom» then decide ((words.drop 9).take 1 = ["לאדום"]) else
  false

theorem textualCase  :
    (inPassage «obadiah» = true ∧
     inPassage «edom» = true ∧
     (words.drop 3).take 7 = ["חזון", "עובדיהו", "כה", "אמר", "ה'", "אלהים", "לאדום"]) ∧
    (roles64 ≠ roles64.swap ∧ words.idxOf "עובדיהו" < words.idxOf "לאדום") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «obadiah» = true ∧
     inPassage «edom» = true ∧
     (words.drop 11).take 4 = ["מאי", "שנא", "עובדיה", "לאדום"]) ∧
    (tail64 = ["מאי","שנא","עובדיה","לאדום"] ∧ words.count "לאדום" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ObadiahAndTheObjectOfTheVision
