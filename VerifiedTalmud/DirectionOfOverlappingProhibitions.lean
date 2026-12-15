import VerifiedTalmud.Catalog
/-! 77b:11–13. Restrict the comparison to unequal severity and the proposed reading of the Rabbis. Apply the stated inference from stronger to weaker and introduce no special exception for the priesthood. -/
namespace Talmud.DirectionOfOverlappingProhibitions
open Catalog

def paragraph11 : List String := ["אפי'", "תימא", "רבנן", "כי", "אמרי", "רבנן", "איסור", "חל", "על", "איסור", "ה\"מ", "איסור", "חמור", "על", "איסור", "קל", "אבל", "איסור", "קל", "על", "איסור", "חמור", "לא", "חייל"]
def paragraph12 : List String := ["איכא", "דאמרי", "הא", "מני", "רבנן", "היא", "דאמרי", "איסור", "חל", "על", "איסור", "וכי", "אמרי", "רבנן", "איסור", "חל", "על", "איסור", "הני", "מילי", "איסור", "חמור", "על", "איסור", "קל", "אבל", "איסור", "קל", "על", "איסור", "חמור", "לא", "חייל", "דאי", "ר\"ש", "השתא", "איסור", "חמור", "על", "איסור", "קל", "לא", "חייל", "איסור", "קל", "על", "איסור", "חמור", "מיבעיא"]
def paragraph13 : List String := ["מהו", "דתימא", "איסור", "כהונה", "שאני", "קמ\"ל"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev secondApplies (rabbis strongerSecond : Bool) := rabbis && strongerSecond

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 58).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 13 = ["איסור", "חמור", "על", "איסור", "קל", "אבל", "איסור", "קל", "על", "איסור", "חמור", "לא", "חייל"]) ∧
    (secondApplies true s ≠ secondApplies true (!s)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 57).take 10 = ["דאי", "ר\"ש", "השתא", "איסור", "חמור", "על", "איסור", "קל", "לא", "חייל"] ∧
     (words.drop 73).take 6 = ["מהו", "דתימא", "איסור", "כהונה", "שאני", "קמ\"ל"]) ∧
    (secondApplies true s ≠ secondApplies false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DirectionOfOverlappingProhibitions
