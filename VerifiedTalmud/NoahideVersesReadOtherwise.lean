import VerifiedTalmud.Catalog
/-! 57a:5–7. The flags mark the view that derives the Noahide prohibitions from these verses and that the act is listed by the verse. The other view reads “be fruitful” as a mere blessing, so it forbids nothing. Same flags. The first view derives mixtures from “of the birds after their kind”; the other reads it as companionship only. The prohibition needs both the view and the verse. -/
namespace Talmud.NoahideVersesReadOtherwise
open Catalog

def paragraph5 : List String := ["אבר", "מן", "החי", "דכתיב", "(בראשית", "ט,", "ד)", "אך", "בשר", "בנפשו", "דמו", "לא", "תאכלו", "ואידך", "ההוא", "למישרי", "שרצים", "הוא", "דאתא"]
def paragraph6 : List String := ["סירוס", "דכתיב", "(בראשית", "ט,", "ז)", "שרצו", "בארץ", "ורבו", "בה", "ואידך", "לברכה", "בעלמא"]
def paragraph7 : List String := ["כלאים", "דכתיב", "(בראשית", "ו,", "כ)", "מהעוף", "למינהו", "ואידך", "ההוא", "לצותא", "בעלמא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev verseForbids (firstView listedHere : Bool) : Bool := firstView && listedHere

theorem textualCase (l : Bool) :
    ((words.drop 24).take 7 = ["שרצו", "בארץ", "ורבו", "בה", "ואידך", "לברכה", "בעלמא"]) ∧
    (verseForbids false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (v l : Bool) :
    ((words.drop 36).take 6 = ["מהעוף", "למינהו", "ואידך", "ההוא", "לצותא", "בעלמא"]) ∧
    (verseForbids v l = true ↔ v = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases l <;> decide

end Talmud.NoahideVersesReadOtherwise
