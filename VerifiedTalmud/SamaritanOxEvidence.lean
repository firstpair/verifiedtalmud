import VerifiedTalmud.Catalog
/-! 85b:14–17. Hold the baraitot’s treatment of cursing fixed. Under their shared premise, equating striking with cursing changes the result for striking. The passage treats the ox clause as evidence of recognition. Under that premise the denial of a separate striking prohibition requires the analogy. -/
namespace Talmud.SamaritanOxEvidence
open Catalog

def paragraph14 : List String := ["לימא", "הני", "תנאי", "כהני", "תנאי", "דתני", "חדא", "כותי", "אתה", "מצווה", "על", "הכאתו", "ואי", "אתה", "מצווה", "על", "קללתו", "ותניא", "אידך", "אי", "אתה", "מצווה", "לא", "על", "קללתו", "ולא", "על", "הכאתו"]
def paragraph15 : List String := ["סברוה", "דכולי", "עלמא", "כותים", "גירי", "אמת", "הן", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "מקשינן", "הכאה", "לקללה", "ומר", "סבר", "לא", "מקשינן", "הכאה", "לקללה"]
def paragraph16 : List String := ["לא", "דכ\"ע", "לא", "מקשינן", "הכאה", "לקללה", "והכא", "בהא", "קמיפלגי", "מר", "סבר", "כותים", "גירי", "אמת", "הן", "ומר", "סבר", "כותים", "גירי", "אריות", "הן"]
def paragraph17 : List String := ["אי", "הכי", "היינו", "דקתני", "עלה", "ושורו", "כישראל", "אלא", "שמע", "מינה", "בהיקישא", "פליגי", "ש\"מ:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def forbidsStriking (recognized equates : Bool) : Bool := recognized && !equates

theorem textualCase  :
    ((words.drop 8).take 9 = ["אתה", "מצווה", "על", "הכאתו", "ואי", "אתה", "מצווה", "על", "קללתו"] ∧
     (words.drop 39).take 11 = ["דמר", "סבר", "מקשינן", "הכאה", "לקללה", "ומר", "סבר", "לא", "מקשינן", "הכאה", "לקללה"]) ∧
    (forbidsStriking true false = true ∧ forbidsStriking true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (recognized equates : Bool) :
    ((words.drop 59).take 12 = ["מר", "סבר", "כותים", "גירי", "אמת", "הן", "ומר", "סבר", "כותים", "גירי", "אריות", "הן"] ∧
     (words.drop 76).take 2 = ["ושורו", "כישראל"] ∧
     (words.drop 81).take 2 = ["בהיקישא", "פליגי"]) ∧
    ((recognized = true ∧ forbidsStriking recognized equates = false) ↔ recognized = true ∧ equates = true) := by
  refine ⟨by decide, ?_⟩
  cases recognized <;> cases equates <;> decide

end Talmud.SamaritanOxEvidence
