import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 89a:18–19. A true flag means the qualifying explanation circulated together with the rumor. The second flag marks a betrothal item found to be worth less than a peruta, as in the case sent to Abaye. -/
namespace Talmud.RumorAndPretext
open Catalog

def paragraph18 : List String := ["ההיא", "דנפק", "עלה", "קלא", "דאיקדשה", "לבר", "בי", "רב", "אתייה", "רב", "חמא", "לאבוה", "אמר", "ליה", "אימא", "לי", "היכי", "הוה", "עובדא", "אמר", "ליה", "על", "תנאי", "קדיש", "אדעתא", "דלא", "אזיל", "לבי", "חוזאי", "ואזל", "א\"ל", "כיון", "דבעידנא", "דהואי", "קלא", "לא", "הואי", "אמתלא", "לאו", "כל", "כמינך", "דמחזקת", "אמתלא"]
def paragraph19 : List String := ["ההיא", "דנפק", "עלה", "קלא", "דאיקדשה", "באציפא", "דתוחלא", "בעינא", "דבי", "שיפי", "שלחה", "רב", "אידי", "בר", "אבין", "לקמיה", "דאביי", "כי", "האי", "גוונא", "מאי", "אמר", "ליה", "אפי'", "למאן", "דאמר", "לא", "מבטלינן", "קלא", "בהא", "מבטלינן", "קלא", "מימר", "אמרי", "עיינו", "בהו", "רבנן", "בקידושיה", "ולא", "הוה", "בהו", "שוה", "פרוטה:"]

def words : List String := paragraph18 ++ paragraph19
abbrev accepted (atRumor : Bool) := atRumor
abbrev cancel (general worthless : Bool) := general || worthless

def inPassage (p : Person) : Bool :=
  if p = «rav-hama» then decide ((words.drop 9).take 2 = ["רב", "חמא"]) else
  if p = «abaye» then decide ((words.drop 59).take 1 = ["דאביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((paragraph19.drop 11).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  false

theorem textualCase (t : Bool) :
    (participant «rav-idi-bar-avin-unspecified» = true) ∧
    ((inPassage «rav-hama» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 7 = ["כיון", "דבעידנא", "דהואי", "קלא", "לא", "הואי", "אמתלא"]) ∧
    (accepted t = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (w : Bool) :
    (participant «rav-idi-bar-avin-unspecified» = true) ∧
    ((inPassage «rav-hama» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 72).take 3 = ["בהא", "מבטלינן", "קלא"] ∧
     (words.drop 81).take 5 = ["ולא", "הוה", "בהו", "שוה", "פרוטה:"]) ∧
    (cancel false w = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RumorAndPretext
