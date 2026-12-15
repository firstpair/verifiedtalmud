import VerifiedTalmud.Catalog
/-! 18a:9–11. The output identifies only the region expressly called pure for each location of impurity. The opposing reply treats these rules as a received tradition in impurity law. This invariance alone does not decide the law of sukkah gaps. -/
namespace Talmud.AnOpeningAndTheLimitsOfAnalogy
open Catalog

def paragraph9 : List String := ["מאי", "טעמא", "דמאן", "דאמר", "אין", "לבוד", "באמצע", "דתנן", "ארובה", "שבבית", "ובה", "פותח", "טפח", "טומאה", "בבית", "כולו", "טמא", "מה", "שכנגד", "ארובה", "טהור", "טומאה", "כנגד", "ארובה", "כל", "הבית", "כולו", "טהור"]
def paragraph10 : List String := ["אין", "בארובה", "פותח", "טפח", "טומאה", "בבית", "כנגד", "ארובה", "טהור", "טומאה", "כנגד", "ארובה", "כל", "הבית", "כולו", "טהור"]
def paragraph11 : List String := ["ואידך", "שאני", "הלכות", "טומאה", "דהכי", "גמירי", "להו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev opening66 (wide underOpening : Bool) := let clause := if wide then paragraph9 else paragraph10; if underOpening then (clause.reverse.take 4).reverse else (clause.drop (clause.idxOf "טהור" - 1)).take 2

theorem textualCase (under : Bool) :
    ((words.drop 10).take 3 = ["ובה", "פותח", "טפח"] ∧
     (words.drop 13).take 8 = ["טומאה", "בבית", "כולו", "טמא", "מה", "שכנגד", "ארובה", "טהור"] ∧
     (words.drop 21).take 7 = ["טומאה", "כנגד", "ארובה", "כל", "הבית", "כולו", "טהור"]) ∧
    ((opening66 true under = ["כל","הבית","כולו","טהור"] ↔ under = true) ∧ (opening66 true under = ["ארובה","טהור"] ↔ under = false)) := by
  refine ⟨by decide, ?_⟩
  cases under <;> decide

theorem consequence (u : Bool) :
    ((words.drop 28).take 4 = ["אין", "בארובה", "פותח", "טפח"] ∧
     (words.drop 34).take 3 = ["כנגד", "ארובה", "טהור"] ∧
     (words.drop 37).take 7 = ["טומאה", "כנגד", "ארובה", "כל", "הבית", "כולו", "טהור"] ∧
     (words.drop 45).take 6 = ["שאני", "הלכות", "טומאה", "דהכי", "גמירי", "להו"]) ∧
    (opening66 false u = opening66 true u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AnOpeningAndTheLimitsOfAnalogy
