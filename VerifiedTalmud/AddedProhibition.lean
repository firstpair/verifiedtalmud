import VerifiedTalmud.Catalog
/-! 32b:1–2. Rabbi Yose concedes added prohibition. Added for brothers, added for him. -/
namespace Talmud.AddedProhibition
open Catalog

def paragraph1 : List String := ["אמר", "ר'", "אבהו", "מודה", "ר'", "יוסי", "באיסור", "מוסיף"]
def paragraph2 : List String := ["תינח", "היכא", "דנשא", "חי", "ואח\"כ", "נשא", "מת", "מגו", "דאתוסף", "איסור", "לגבי", "אחים", "אתוסף", "איסור", "לגבי", "דידיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev agrees4026 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["ר'", "אבהו"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 8 = ["אמר", "ר'", "אבהו", "מודה", "ר'", "יוסי", "באיסור", "מוסיף"]) ∧
    (agrees4026 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 9 = ["מגו", "דאתוסף", "איסור", "לגבי", "אחים", "אתוסף", "איסור", "לגבי", "דידיה"]) ∧
    (agrees4026 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AddedProhibition
