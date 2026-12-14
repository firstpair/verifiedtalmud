import VerifiedTalmud.Catalog
/-! 51a:10–11. If the rule held for every woman, the special case would add nothing. The first flag records such a general rule. The analogy copies the status of the source verse to the target verse. Two targets agree exactly when their sources do. -/
namespace Talmud.PriestDaughterAnalogy
open Catalog

def paragraph10 : List String := ["או", "אינו", "אומר", "אביה", "אלא", "להוציא", "את", "כל", "אדם", "אלא", "מאי", "ניהו", "שזינתה", "מאביה", "מאי", "איריא", "בת", "כהן", "אפילו", "בת", "ישראל", "נמי"]
def paragraph11 : List String := ["דאמר", "רבא", "אמר", "לי", "רב", "יצחק", "בר", "אבודימי", "אתיא", "הנה", "הנה"]

def words : List String := paragraph10 ++ paragraph11
abbrev applies (general priest : Bool) := general || priest
abbrev transfer (source : Bool) := source

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 22).take 2 = ["דאמר", "רבא"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 27).take 3 = ["יצחק", "בר", "אבודימי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 14).take 8 = ["מאי", "איריא", "בת", "כהן", "אפילו", "בת", "ישראל", "נמי"]) ∧
    (applies true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 30).take 3 = ["אתיא", "הנה", "הנה"]) ∧
    (transfer a = transfer b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PriestDaughterAnalogy
