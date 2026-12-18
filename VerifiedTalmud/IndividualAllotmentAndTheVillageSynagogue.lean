import VerifiedTalmud.Catalog
/-! 12a:7–8. After conquest the baraita distinguishes tribal, family and personal allocation. Test only the ownership prerequisite for house impurity. Even local ownership of the village synagogue leaves the individual portion unidentified. This defeats the proposed city and village distinction. -/
namespace Talmud.IndividualAllotmentAndTheVillageSynagogue
open Catalog

def paragraph7 : List String := ["ודכפרים", "מי", "מטמא", "בנגעים", "והתניא", "לאחוזה", "עד", "שיכבשו", "אותה", "כבשו", "אותה", "ולא", "חלקוה", "לשבטים", "חלקו", "לשבטים", "ולא", "חלקו", "לבית", "אבות", "חלקו", "לבית", "אבות", "ואין", "כל", "אחד", "מכיר", "את", "שלו", "מניין"]
def paragraph8 : List String := ["ת\"ל", "(ויקרא", "יד,", "לה)", "ובא", "אשר", "לו", "הבית", "מי", "שמיוחד", "לו", "יצא", "אלו", "שאין", "מיוחדין", "לו", "אלא", "מחוורתא", "כדשנין", "מעיקרא"]

def words : List String := paragraph7 ++ paragraph8
abbrev assigned2030 (tribe family individual : Bool) := tribe && family && individual

theorem textualCase (t f : Bool) :
    ((words.drop 14).take 16 = ["חלקו", "לשבטים", "ולא", "חלקו", "לבית", "אבות", "חלקו", "לבית", "אבות", "ואין", "כל", "אחד", "מכיר", "את", "שלו", "מניין"]) ∧
    (assigned2030 t f true ≠ assigned2030 t f false ↔ t = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (t f i : Bool) :
    ((words.drop 38).take 8 = ["מי", "שמיוחד", "לו", "יצא", "אלו", "שאין", "מיוחדין", "לו"]) ∧
    ((t && f) ≠ assigned2030 t f i ↔ t = true ∧ f = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> cases i <;> decide

end Talmud.IndividualAllotmentAndTheVillageSynagogue
