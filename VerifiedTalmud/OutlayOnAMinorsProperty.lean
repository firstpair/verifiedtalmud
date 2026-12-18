import VerifiedTalmud.Catalog
/-! 39a:5–7. The flag says whether the wife is a minor. He is treated like one who improves another’s property. -/
namespace Talmud.OutlayOnAMinorsProperty
open Catalog

def paragraph5 : List String := ["ומאי", "שנא", "מהא", "דתנן", "המוציא", "הוצאות", "על", "נכסי", "אשתו", "הוציא", "הרבה", "ואכל", "קימעא", "קימעא", "ואכל", "הרבה", "מה", "שהוציא", "הוציא", "ומה", "שאכל", "אכל"]
def paragraph6 : List String := ["הא", "לא", "דמיא", "אלא", "להא", "(דתנן)", "המוציא", "הוצאות", "על", "נכסי", "אשתו", "קטנה", "כמוציא", "על", "נכסי", "אחר", "דמי", "אלמא", "כיון", "דלא", "סמכא", "דעתיה", "תקינו", "ליה", "רבנן", "כי", "היכי", "דלא", "לפסדינהו", "הכא", "נמי", "תקינו", "ליה", "רבנן", "כי", "היכי", "דלא", "לפסדינהו"]
def paragraph7 : List String := ["וכולן", "שמין", "להם", "כאריס", "וכולן", "לאיתויי", "מאי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev reimbursed2266 (wifeMinor : Bool) := wifeMinor

theorem textualCase  :
    ((words.drop 16).take 6 = ["מה", "שהוציא", "הוציא", "ומה", "שאכל", "אכל"]) ∧
    (reimbursed2266 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 11 = ["המוציא", "הוצאות", "על", "נכסי", "אשתו", "קטנה", "כמוציא", "על", "נכסי", "אחר", "דמי"]) ∧
    (reimbursed2266 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OutlayOnAMinorsProperty
