import VerifiedTalmud.Catalog
/-! 57b:11–13. Hold the subject of the warning fixed. Distinguish the two classes of relationship in the response, using true for the Jewish case. Assign Genesis to the first class and Leviticus to the second in this resolution. The scope is limited to the contrast under discussion. -/
namespace Talmud.DistinguishingTheTwoSourcesOfTheWarning
open Catalog

def paragraph11 : List String := ["ת\"ר", "איש", "מה", "תלמוד", "לומר", "(ויקרא", "יח,", "ו)", "איש", "איש", "לרבות", "את", "הכותים", "שמוזהרין", "על", "העריות", "כישראל"]
def paragraph12 : List String := ["והא", "מהכא", "נפקא", "מהתם", "נפקא", "לאמר", "זה", "גילוי", "עריות"]
def paragraph13 : List String := ["התם", "בעריות", "דידהו", "והכא", "בעריות", "דידן", "דקתני", "סיפא", "בא", "על", "עריות", "ישראל", "נידון", "בדיני", "ישראל"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev coveredBy (leviticus jewishCase : Bool) := leviticus == jewishCase

theorem textualCase (j : Bool) :
    ((words.drop 8).take 5 = ["איש", "איש", "לרבות", "את", "הכותים"] ∧
     (words.drop 17).take 5 = ["והא", "מהכא", "נפקא", "מהתם", "נפקא"]) ∧
    (coveredBy true j = true ∨ coveredBy false j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    ((words.drop 26).take 6 = ["התם", "בעריות", "דידהו", "והכא", "בעריות", "דידן"] ∧
     (words.drop 38).take 3 = ["נידון", "בדיני", "ישראל"]) ∧
    (coveredBy true j ≠ coveredBy false j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.DistinguishingTheTwoSourcesOfTheWarning
