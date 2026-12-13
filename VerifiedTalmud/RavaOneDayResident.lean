import VerifiedTalmud.Catalog
/-! 19a:6. Rava makes the plan for the night of the fourteenth decisive for the visitor’s reading group. Opposite plans force different outcomes. For the visitor in Rava’s case, the local rule and a rule based on permanent residence disagree exactly when no return is planned for that night. -/
namespace Talmud.RavaOneDayResident
open Catalog

def words : List String := ["גמ׳", "אמר", "רבא", "לא", "שנו", "אלא", "שעתיד", "לחזור", "בלילי", "י\"ד", "אבל", "אין", "עתיד", "לחזור", "בלילי", "ארבעה", "עשר", "קורא", "עמהן", "אמר", "רבא", "מנא", "אמינא", "לה", "דכתיב", "(אסתר", "ט,", "יט)", "על", "כן", "היהודים", "הפרזים", "היושבים", "בערי", "הפרזות", "מכדי", "כתיב", "היהודים", "הפרזים", "למה", "לי", "למיכתב", "היושבים", "בערי", "הפרזות", "הא", "קמ\"ל", "דפרוז", "בן", "יומו", "נקרא", "פרוז"]

def readsWithTown (plansReturn : Bool) := !plansReturn

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 16 = ["לא", "שנו", "אלא", "שעתיד", "לחזור", "בלילי", "י\"ד", "אבל", "אין", "עתיד", "לחזור", "בלילי", "ארבעה", "עשר", "קורא", "עמהן"]) ∧
    (readsWithTown a ≠ readsWithTown b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (plans : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 47).take 5 = ["דפרוז", "בן", "יומו", "נקרא", "פרוז"]) ∧
    (readsWithTown plans ≠ false ↔ plans = false) := by
  refine ⟨by decide, ?_⟩
  cases plans <;> decide

end Talmud.RavaOneDayResident
