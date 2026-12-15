import VerifiedTalmud.Catalog
/-! 42a:17–18. In the reply to Rabbi Yosei, fix the continuing restriction on benefit and vary whether the residue can benefit the crops. Grant the comparison with spontaneous breakage for this test. A decree can preserve the objection where benefit remains possible. -/
namespace Talmud.FertilizerAndTheDecreeAfterBreakage
open Catalog

def paragraph17 : List String := ["איתיביה", "רבי", "יוסי", "אומר", "שוחק", "וזורה", "לרוח", "או", "מטיל", "לים", "אמרו", "לו", "אף", "היא", "נעשה", "זבל", "וכתיב", "(דברים", "יג,", "יח)", "לא", "ידבק", "בידך", "מאומה", "מן", "החרם", "אמאי", "תיהוי", "כעבודת", "כוכבים", "שנשתברה", "מאליה"]
def paragraph18 : List String := ["הכא", "נמי", "כדרבא"]

def words : List String := paragraph17 ++ paragraph18
abbrev objection (benefit broken decree : Bool) := benefit && (!broken || decree)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["רבי", "יוסי"]) else
  if p = «rava» then decide ((words.drop 34).take 1 = ["כדרבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 6 = ["אמרו", "לו", "אף", "היא", "נעשה", "זבל"]) ∧
    (objection b false false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 6 = ["אמאי", "תיהוי", "כעבודת", "כוכבים", "שנשתברה", "מאליה"] ∧
     (words.drop 32).take 3 = ["הכא", "נמי", "כדרבא"]) ∧
    (objection b true true ≠ objection b true false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FertilizerAndTheDecreeAfterBreakage
