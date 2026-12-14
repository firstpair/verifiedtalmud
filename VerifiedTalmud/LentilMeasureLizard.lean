import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52a:2–3. The first flag marks a lentil’s bulk. The second marks a creature that had received life, the condition Rav Shemaya makes explicit. Rav Shemaya ties the measure to the size at which the skink is first formed. -/
namespace Talmud.LentilMeasureLizard
open Catalog

def paragraph2 : List String := ["הא", "כיצד", "עד", "שיגע", "במקצתן", "שהוא", "ככולן", "ושיערו", "חכמים", "בכעדשה", "שכן", "החומט", "תחלת", "ברייתו", "בכעדשה", "ש\"מ", "שיעורא", "גמירי", "לה"]
def paragraph3 : List String := ["אמר", "רב", "שמעיה", "כי", "בעינן", "שיעורא", "דבדלא", "הויא", "כעדשה", "לא", "מטמא", "דלא", "נפלה", "בה", "נשמה", "אבל", "נפלה", "בה", "נשמה", "לא", "תיבעי", "לך:"]

def words : List String := paragraph2 ++ paragraph3
abbrev defiles (lentil ensouled : Bool) := lentil && ensouled

def inPassage (p : Person) : Bool :=
  if p = «rav-shemaya» then decide ((words.drop 21).take 1 = ["שמעיה"]) else
  false

theorem textualCase (l e : Bool) :
    (inPassage «rav-shemaya» = true ∧
     (words.drop 7).take 3 = ["ושיערו", "חכמים", "בכעדשה"]) ∧
    (defiles l e = true ↔ l = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-shemaya» = true ∧
     (words.drop 25).take 9 = ["דבדלא", "הויא", "כעדשה", "לא", "מטמא", "דלא", "נפלה", "בה", "נשמה"]) ∧
    (defiles false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.LentilMeasureLizard
