import VerifiedTalmud.Catalog
/-! 70a:15–16. He requires a whole matter, not half; the first flag marks a whole matter, the second his view. Two versions: his father Abba Ḥalafta went to Rabbi Yoḥanan ben Nuri, or the reverse. Version 1 makes Rabbi Yoḥanan ben Nuri the teacher, version 2 Abba Ḥalafta. -/
namespace Talmud.WholeTestimonyAndTheTeacher
open Catalog

def paragraph15 : List String := ["ר'", "עקיבא", "האמר", "דבר", "ולא", "חצי", "דבר"]
def paragraph16 : List String := ["דתניא", "אמר", "רבי", "יוסי", "כשהלך", "אבא", "חלפתא", "אצל", "ר'", "יוחנן", "בן", "נורי", "ללמוד", "תורה", "ואמרי", "לה", "רבי", "יוחנן", "בן", "נורי", "אצל", "אבא"]

def words : List String := paragraph15 ++ paragraph16
abbrev counts (wholeMatter akivaView : Bool) := wholeMatter || !akivaView
abbrev teacherOf (version : Nat) : String := if version = 1 then "Yohanan ben Nuri" else "Abba Halafta"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 2 = ["עקיבא", "האמר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 3 = ["רבי", "יוסי", "כשהלך"]) else
  if p = «abba-halafta» then decide ((words.drop 12).take 3 = ["אבא", "חלפתא", "אצל"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 16).take 4 = ["יוחנן", "בן", "נורי", "ללמוד"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abba-halafta» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 2).take 5 = ["האמר", "דבר", "ולא", "חצי", "דבר"]) ∧
    (counts w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abba-halafta» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 21).take 8 = ["ואמרי", "לה", "רבי", "יוחנן", "בן", "נורי", "אצל", "אבא"]) ∧
    (teacherOf 1 = "Yohanan ben Nuri" ∧ teacherOf 2 = "Abba Halafta") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WholeTestimonyAndTheTeacher
