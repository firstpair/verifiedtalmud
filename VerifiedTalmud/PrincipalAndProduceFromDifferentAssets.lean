import VerifiedTalmud.Catalog
/-! 14b:13–16. The principal can reach such assets. Recovery for produce is restricted to unencumbered property. Both claims can reach free assets. The first reconstruction involving a creditor and the renewed question about a purchaser concern the parties to the claim. -/
namespace Talmud.PrincipalAndProduceFromDifferentAssets
open Catalog

def paragraph13 : List String := ["היכי", "דמי", "אילימא", "כדקתני", "גזלן", "ממאן", "גבי", "אלא", "לאו", "כגון", "שגזל", "שדה", "מחבירו", "ומכרה", "לאחר", "והשביחה"]
def paragraph14 : List String := ["א\"ל", "לאו", "תרוצי", "קא", "מתרצת", "תריץ", "נמי", "בבעל", "חוב"]
def paragraph15 : List String := ["ת\"ש", "לאכילת", "פירות", "כיצד", "הרי", "שגזל", "שדה", "מחבירו", "והרי", "היא", "יוצאה", "מתחת", "ידו", "כשהוא", "גובה", "גובה", "את", "הקרן", "מנכסים", "משועבדים", "ופירות", "גובה", "מנכסים", "בני", "חורין"]
def paragraph16 : List String := ["היכי", "דמי", "אילימא", "כדקתני", "גזלן", "ממאן", "גבי", "אלא", "לאו", "כגון", "שגזל", "שדה", "מחבירו", "ומכרה", "לאחר", "והשביחה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev recovery249 (principal encumbered : Bool) := principal || !encumbered

theorem textualCase (p : Bool) :
    ((words.drop 40).take 10 = ["גובה", "את", "הקרן", "מנכסים", "משועבדים", "ופירות", "גובה", "מנכסים", "בני", "חורין"]) ∧
    (recovery249 p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 21).take 4 = ["תריץ", "נמי", "בבעל", "חוב"] ∧
     (words.drop 57).take 9 = ["אלא", "לאו", "כגון", "שגזל", "שדה", "מחבירו", "ומכרה", "לאחר", "והשביחה"]) ∧
    (recovery249 p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PrincipalAndProduceFromDifferentAssets
