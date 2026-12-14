import VerifiedTalmud.Catalog
/-! 27b:2–4. Test the proposed implication between the two eligibility flags in the argument about Rabbi Meir and Rabbi Yose. Among all pairs of eligibility values, only the profile attributed here to Rabbi Yose defeats the forward implication while satisfying its converse. -/
namespace Talmud.YoseEligibilityCounterexample
open Catalog

def paragraph2 : List String := ["א\"ל", "מאי", "דעתיך", "כר'", "מאיר", "רבי", "מאיר", "ורבי", "יוסי", "הלכה", "כרבי", "יוסי", "ורבי", "יוסי", "האמר", "הוזם", "בדיני", "ממונות", "כשר", "לדיני", "נפשות"]
def paragraph3 : List String := ["אמר", "ליה", "רב", "פפי", "הני", "מילי", "היכא", "דלא", "סתם", "לן", "תנא", "כרבי", "מאיר", "הכא", "סתם", "לן", "תנא", "כרבי", "מאיר"]
def paragraph4 : List String := ["ממאי", "אילימא", "מהא", "דתנן", "כל", "הראוי", "לדון", "דיני", "נפשות", "ראוי", "לדון", "דיני", "ממונות", "מני", "אילימא", "רבי", "יוסי", "היא", "הא", "איכא", "עד", "זומם", "דממון", "דכשר", "לדיני", "נפשות", "ופסול", "לדיני", "ממונות", "אלא", "לאו", "רבי", "מאיר", "היא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev inclusion (capital civil : Bool) := capital == false || civil

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 1 = ["מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 8).take 1 = ["יוסי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 44).take 9 = ["כל", "הראוי", "לדון", "דיני", "נפשות", "ראוי", "לדון", "דיני", "ממונות"] ∧
     (words.drop 58).take 5 = ["הא", "איכא", "עד", "זומם", "דממון"]) ∧
    (inclusion a b = false ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 63).take 6 = ["דכשר", "לדיני", "נפשות", "ופסול", "לדיני", "ממונות"] ∧
     (words.drop 69).take 5 = ["אלא", "לאו", "רבי", "מאיר", "היא"]) ∧
    (inclusion a b = false ∧ inclusion b a = true ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YoseEligibilityCounterexample
