import VerifiedTalmud.Catalog
/-! 23a:9–11. Retained denotes the permission for benefit inferred from the possessive term. The second condition distinguishes an incidental catch. Compare the restriction alone with the textual permission as limited by the previous answer. -/
namespace Talmud.AnIncidentalCatchAndThePermissionToSell
open Catalog

def paragraph9 : List String := ["והרי", "שרצים", "דרחמנא", "אמר", "(ויקרא", "יא,", "מא)", "שקץ", "הוא", "לא", "יאכל", "ותנן", "ציידי", "חיה", "ועופות", "ודגים", "שנזדמנו", "להם", "מינין", "טמאין", "מותרין", "למוכרן", "לנכרים", "שאני", "התם", "דאמר", "קרא", "לכם", "שלכם", "יהא"]
def paragraph10 : List String := ["אי", "הכי", "אפי'", "לכתחלה", "נמי", "שאני", "הכא", "דאמר", "קרא", "יהיו", "בהוייתן", "יהו"]
def paragraph11 : List String := ["ולחזקיה", "למה", "לי", "למיכתב", "לא", "יאכל", "ומייתי", "לכם", "למישרייה", "לא", "לכתוב", "רחמנא", "לא", "יאכל", "ולא", "בעי", "לכם", "אמר", "לך", "חזקיה", "טעמא", "דידי", "נמי", "מהכא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev maySell (retained incidental : Bool) := retained && incidental
abbrev respondent := «hizkiyah-b-hiyya»

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 42).take 1 = ["ולחזקיה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 16).take 7 = ["שנזדמנו", "להם", "מינין", "טמאין", "מותרין", "למוכרן", "לנכרים"] ∧
     (words.drop 27).take 3 = ["לכם", "שלכם", "יהא"] ∧
     (words.drop 39).take 3 = ["יהיו", "בהוייתן", "יהו"]) ∧
    (maySell true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 42).take 9 = ["ולחזקיה", "למה", "לי", "למיכתב", "לא", "יאכל", "ומייתי", "לכם", "למישרייה"] ∧
     (words.drop 59).take 7 = ["אמר", "לך", "חזקיה", "טעמא", "דידי", "נמי", "מהכא"]) ∧
    (respondent = «hizkiyah-b-hiyya» ∧ (maySell true i ≠ maySell false i ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.AnIncidentalCatchAndThePermissionToSell
