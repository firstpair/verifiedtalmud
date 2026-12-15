import VerifiedTalmud.Catalog
/-! 28a:2–5. Count reproduction and terrestrial sustenance for fowl. The account of origin in mud denies the third resemblance. Treat the two and three resemblances as lower bounds under the respective priorities. -/
namespace Talmud.FowlAndTheTwoGeneralizations
open Catalog

def paragraph2 : List String := ["אלא", "אמר", "רבינא", "עופות", "איכא", "בינייהו", "למאן", "דאמר", "פרי", "מפרי", "וגידולי", "קרקע", "הני", "נמי", "גידולי", "קרקע", "נינהו", "למאן", "דאמר", "ולד", "ולדות", "הארץ", "הני", "עופות", "מן", "הרקק", "נבראו"]
def paragraph3 : List String := ["מאן", "דמרבי", "עופות", "מאי", "טעמיה", "ומאן", "דממעיט", "עופות", "מאי", "טעמיה"]
def paragraph4 : List String := ["מאן", "דמרבי", "עופות", "קסבר", "כללא", "בתרא", "דוקא", "פרט", "וכלל", "נעשה", "כלל", "מוסף", "על", "הפרט", "ואיתרבו", "להו", "כל", "מילי", "ואהני", "כללא", "קמא", "למעוטי", "כל", "דלא", "דמי", "ליה", "משני", "צדדין"]
def paragraph5 : List String := ["ומאן", "דממעט", "עופות", "קסבר", "כללא", "קמא", "דווקא", "כלל", "ופרט", "ואין", "בכלל", "אלא", "מה", "שבפרט", "הני", "אין", "מידי", "אחרינא", "לא", "ואהני", "כללא", "בתרא", "לרבויי", "כל", "דדמי", "ליה", "משלשה", "צדדין:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev included (lastPrimary : Bool) (traits : Nat) := traits ≥ (if lastPrimary then 2 else 3)

theorem textualCase  :
    ((words.drop 3).take 3 = ["עופות", "איכא", "בינייהו"] ∧
     (words.drop 12).take 5 = ["הני", "נמי", "גידולי", "קרקע", "נינהו"] ∧
     (words.drop 22).take 5 = ["הני", "עופות", "מן", "הרקק", "נבראו"]) ∧
    (included true 2 ∧ ¬ included false 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 41).take 3 = ["כללא", "בתרא", "דוקא"] ∧
     (words.drop 63).take 2 = ["משני", "צדדין"] ∧
     (words.drop 69).take 3 = ["כללא", "קמא", "דווקא"] ∧
     (words.drop 91).take 2 = ["משלשה", "צדדין:"]) ∧
    ((included true n ∧ ¬ included false n) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  simp [included] <;> omega

end Talmud.FowlAndTheTwoGeneralizations
