import VerifiedTalmud.Catalog
/-! 114b:6–7. The brothers are legally competent. The first branch leaves the surviving brother married to the legally competent sister. Count the required release documents and rites only. The second branch distinguishes release of the existing wife from release of the widow. The reply cites the husband’s prohibition. -/
namespace Talmud.WhichSisterSurvivesInTheComparison
open Catalog

def paragraph6 : List String := ["תא", "שמע", "שני", "אחין", "פקחין", "נשואין", "שתי", "אחיות", "אחת", "פקחת", "ואחת", "חרשת", "מת", "פקח", "בעל", "חרשת", "מה", "יעשה", "פקח", "בעל", "פקחת", "תצא", "משום", "אחות", "אשה", "מת", "פקח", "בעל", "פקחת", "מה", "יעשה", "פקח", "בעל", "חרשת", "מוציא", "את", "אשתו", "בגט", "ואשת", "אחיו", "בחליצה"]
def paragraph7 : List String := ["ואמאי", "מוציא", "את", "אשתו", "בגט", "תיתיב", "גביה", "קטן", "אוכל", "נבלות", "הוא", "משום", "איסורא", "דידיה"]

def words : List String := paragraph6 ++ paragraph7
abbrev remedies (competentWifeDied : Bool) := if competentWifeDied then ["get","halitza"] else []

theorem textualCase  :
    ((words.drop 12).take 4 = ["מת", "פקח", "בעל", "חרשת"] ∧
     (words.drop 21).take 4 = ["תצא", "משום", "אחות", "אשה"]) ∧
    (remedies false = []) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 25).take 4 = ["מת", "פקח", "בעל", "פקחת"] ∧
     (words.drop 34).take 7 = ["מוציא", "את", "אשתו", "בגט", "ואשת", "אחיו", "בחליצה"] ∧
     (words.drop 52).take 3 = ["משום", "איסורא", "דידיה"]) ∧
    (remedies d = ["get","halitza"] ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhichSisterSurvivesInTheComparison
