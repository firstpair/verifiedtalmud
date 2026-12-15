import VerifiedTalmud.Catalog
/-! 56b:12–13. Count cue words after the introductory label. A mnemonic mention alone does not identify a speaker. Read the objector after the verb and the prefixed lamed as introducing the addressee. -/
namespace Talmud.MnemonicBeforeYosefsChallenge
open Catalog

def paragraph12 : List String := ["(סימן", "החזירה", "לעולם", "השב", "חייא", "אמרת", "נשבר", "שכר)"]
def paragraph13 : List String := ["איתיביה", "רב", "יוסף", "לרבה"]

def words : List String := paragraph12 ++ paragraph13
abbrev cues := paragraph12.drop 1
abbrev objector := (paragraph13.drop 1).take 2
abbrev recipient := paragraph13.drop 3

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 2 = ["רב", "יוסף"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 1 = ["לרבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 4).take 4 = ["חייא", "אמרת", "נשבר", "שכר)"]) ∧
    (cues[3]? = some "חייא" ∧ "חייא" ∉ paragraph13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 4 = ["איתיביה", "רב", "יוסף", "לרבה"]) ∧
    (objector = ["רב","יוסף"] ∧ recipient = ["לרבה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MnemonicBeforeYosefsChallenge
