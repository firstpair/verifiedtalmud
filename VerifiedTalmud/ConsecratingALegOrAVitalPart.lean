import VerifiedTalmud.Catalog
/-! 135a:18. Use the leg as the example of a part on which life does not depend. The declaration concerns an altar offering. Assume the stated distinction exhausts the two cases under comparison. -/
namespace Talmud.ConsecratingALegOrAVitalPart
open Catalog

def words : List String := ["ומנא", "תימרא", "דאמר", "ר'", "יוסי", "והלא", "במוקדשין", "האומר", "רגלה", "של", "זו", "עולה", "כולה", "עולה", "ואפי'", "לר\"מ", "דאמר", "אין", "כולה", "עולה", "הני", "מילי", "דאקדיש", "דבר", "שאין", "הנשמה", "תלויה", "בו", "אבל", "הקדיש", "דבר", "שהנשמה", "תלויה", "בו", "קדשה"]

abbrev whole (yose vital : Bool) := yose || vital

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbi-meir» then decide ((words.drop 15).take 1 = ["לר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 7 = ["האומר", "רגלה", "של", "זו", "עולה", "כולה", "עולה"]) ∧
    (whole true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 8 = ["הני", "מילי", "דאקדיש", "דבר", "שאין", "הנשמה", "תלויה", "בו"] ∧
     (words.drop 28).take 7 = ["אבל", "הקדיש", "דבר", "שהנשמה", "תלויה", "בו", "קדשה"]) ∧
    (whole false v = whole true v ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ConsecratingALegOrAVitalPart
