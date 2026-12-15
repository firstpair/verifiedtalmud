import VerifiedTalmud.Catalog
/-! 62b:1–5. Fix a shared courtyard and model the two populations and presence states in the proposed answer. Compare the stated extension to an absent Israelite with the presence-dependent decree in the other case. -/
namespace Talmud.AbsenceAndTheCourtyardDecree
open Catalog

def paragraph1 : List String := ["אמר", "מר", "חצירו", "של", "עכו\"ם", "הרי", "הוא", "כדיר", "של", "בהמה", "והא", "אנן", "תנן", "הדר", "עם", "העכו\"ם", "בחצר", "הרי", "זה", "אוסר", "עליו"]
def paragraph2 : List String := ["לא", "קשיא", "הא", "דאיתיה", "הא", "דליתיה"]
def paragraph3 : List String := ["ומאי", "קסבר", "אי", "קסבר", "דירה", "בלא", "בעלים", "שמה", "דירה", "אפי'", "עכו\"ם", "נמי", "ניתסר", "ואי", "קסבר", "דירה", "בלא", "בעלים", "לא", "שמה", "דירה", "אפילו", "ישראל", "נמי", "לא", "ניתסר"]
def paragraph4 : List String := ["לעולם", "קסבר", "דירה", "בלא", "בעלים", "לא", "שמה", "דירה", "וישראל", "דכי", "איתיה", "אסר", "כי", "ליתיה", "גזרו", "ביה", "רבנן"]
def paragraph5 : List String := ["עכו\"ם", "דכי", "איתיה", "גזירה", "שמא", "ילמד", "ממעשיו", "כי", "איתיה", "אסר", "כי", "ליתיה", "לא", "אסר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev basic (israelite present : Bool) := israelite && present
abbrev restricted (israelite present : Bool) := israelite || present

theorem textualCase (j p : Bool) :
    ((words.drop 42).take 6 = ["דירה", "בלא", "בעלים", "לא", "שמה", "דירה"] ∧
     (words.drop 65).take 5 = ["כי", "ליתיה", "גזרו", "ביה", "רבנן"]) ∧
    (basic j p ≠ restricted j p ↔ j ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases p <;> decide

theorem consequence (j : Bool) :
    ((words.drop 70).take 14 = ["עכו\"ם", "דכי", "איתיה", "גזירה", "שמא", "ילמד", "ממעשיו", "כי", "איתיה", "אסר", "כי", "ליתיה", "לא", "אסר"]) ∧
    (restricted j true ≠ restricted j false ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.AbsenceAndTheCourtyardDecree
