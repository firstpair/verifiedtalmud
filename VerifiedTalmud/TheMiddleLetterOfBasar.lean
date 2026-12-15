import VerifiedTalmud.Catalog
/-! 5a:20. Read the marked words directly. The initial mem has the medial form before its conversion to a final letter. Compare the medial letter of basar with samekh in seruha and shin in sheol. Phonetic similarity is not tested. -/
namespace Talmud.TheMiddleLetterOfBasar
open Catalog

def words : List String := ["א\"ר", "יוחנן", "אד\"ם", "א\"פר", "ד\"ם", "מ\"רה", "בש\"ר", "ב\"ושה", "ס\"רוחה", "ר\"מה", "איכא", "דאמרי", "שאול", "דכתיב", "בשין"]

abbrev initial (i : Nat) := words[i]!.toList.head?
abbrev middle := words[6]!.toList[1]?

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 4 = ["אד\"ם", "א\"פר", "ד\"ם", "מ\"רה"]) ∧
    ([initial 3, initial 4, initial 5] = "אדמ".toList.map some) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["בש\"ר", "ב\"ושה", "ס\"רוחה", "ר\"מה"] ∧
     (words.drop 10).take 5 = ["איכא", "דאמרי", "שאול", "דכתיב", "בשין"]) ∧
    (middle ≠ initial 8 ∧ middle = initial 12 ∧ middle = some 'ש') := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMiddleLetterOfBasar
