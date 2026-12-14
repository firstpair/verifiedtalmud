import VerifiedTalmud.Catalog
/-! 59b:13–15. Rabbi Yosei holds that a person is bound also by the end of his words, so a second improper intention invalidates the offering. The flags mark Rabbi Yosei’s rule and whether each stated intention was proper. Rabbi Meir holds one to the first expression only, so “for its own purpose and not for its own purpose” would be valid; only an improper first intention invalidates it. -/
namespace Talmud.OneRiteTwoIntentions
open Catalog

def paragraph13 : List String := ["גמ׳", "בעי", "רב", "פפא", "בעבודה", "אחת", "תנן", "או", "בשתי", "עבודות", "תנן"]
def paragraph14 : List String := ["בעבודה", "אחת", "תנן", "ורבי", "יוסי", "היא", "דאמר", "אף", "בגמר", "דבריו", "אדם", "נתפס"]
def paragraph15 : List String := ["דאי", "ר\"מ", "הא", "אמר", "תפוס", "לשון", "ראשון"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev invalid (yoseRule firstProper secondProper : Bool) : Bool := if yoseRule then !(firstProper && secondProper) else !firstProper

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 2 = ["ורבי", "יוסי"]) else
  if p = «rabbi-meir» then decide ((words.drop 24).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 5 = ["אף", "בגמר", "דבריו", "אדם", "נתפס"]) ∧
    (invalid true true false = true ∧ invalid true f s = !(f && s)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 27).take 3 = ["תפוס", "לשון", "ראשון"]) ∧
    (invalid false true s = false ∧ invalid false false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OneRiteTwoIntentions
