import VerifiedTalmud.Catalog
/-! 24b:10–12. The first flag marks two men named Yosef ben Shimon in one town, the second a debt document produced against third parties. Such men may produce a bill against others. By the same inference the husband could divorce with a get written for a namesake, though a get must be written for him; the answer turns to witnesses of delivery. Against each other the bill cannot be produced. -/
namespace Talmud.TwoMenOfTheSameName
open Catalog

def paragraph10 : List String := ["כתב", "לגרש", "את", "הגדולה", "לא", "יגרש", "בו", "את", "הקטנה:", "קטנה", "הוא", "דלא", "מצי", "מגרש", "ביה", "הא", "גדולה", "מצי", "מגרש", "ביה"]
def paragraph11 : List String := ["אמר", "רבא", "זאת", "אומרת", "שני", "יוסף", "בן", "שמעון", "הדרין", "בעיר", "אחת", "מוציאין", "שטר", "חוב", "על", "אחרים"]
def paragraph12 : List String := ["א\"ל", "אביי", "אלא", "מעתה", "רישא", "דקתני", "שמי", "כשמך", "פסול", "לגרש", "בו", "שני", "הוא", "דלא", "מצי", "מגרש", "ביה", "הא", "ראשון", "מצי", "מגרש", "ביה", "והא", "אמרינן", "ולא", "אחר", "יכול", "להוציא", "עליהן", "שטר", "חוב"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev mayProduce (twoSameName againstOthers : Bool) := !twoSameName || againstOthers

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 20).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 37).take 3 = ["אביי", "אלא", "מעתה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 22).take 14 = ["זאת", "אומרת", "שני", "יוסף", "בן", "שמעון", "הדרין", "בעיר", "אחת", "מוציאין", "שטר", "חוב", "על", "אחרים"]) ∧
    (mayProduce t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 42).take 5 = ["שמי", "כשמך", "פסול", "לגרש", "בו"]) ∧
    (mayProduce true false = false ∧ mayProduce false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoMenOfTheSameName
