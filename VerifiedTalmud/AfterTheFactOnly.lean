import VerifiedTalmud.Catalog
/-! 75b:17–18. A false argument denotes acting at the outset. The tanna concerned is abbreviated in the text and is not modeled. The flag records that the act was already done. -/
namespace Talmud.AfterTheFactOnly
open Catalog

def paragraph17 : List String := ["אמרוה", "רבנן", "קמיה", "דרבא", "הא", "דלא", "כר\"ש", "דאי", "כר\"ש", "האמר", "מביאין", "קדשים", "לבית", "הפסול"]
def paragraph18 : List String := ["אמר", "להו", "אפילו", "תימרו", "ר\"ש", "הני", "מילי", "דאיעבד", "לכתחילה", "לא", "ולכתחילה", "לא", "איתיביה", "אביי"]

def words : List String := paragraph17 ++ paragraph18
abbrev allowed (afterFact : Bool) := afterFact

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["דרבא"]) else
  if p = «abaye» then decide ((words.drop 27).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 4 = ["מביאין", "קדשים", "לבית", "הפסול"]) ∧
    (allowed false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 19).take 5 = ["הני", "מילי", "דאיעבד", "לכתחילה", "לא"]) ∧
    (allowed a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AfterTheFactOnly
