import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11a:2–5. Coordinates represent ruler then servants. True means inside. Swapping the occupants reverses both coordinates. Choose the outside party as guardian in either account. Its location stays fixed while the two role assignments differ. -/
namespace Talmud.OnkelosGuardReversal
open Catalog

def paragraph2 : List String := ["אונקלוס", "בר", "קלונימוס", "איגייר", "שדר", "קיסר", "גונדא", "דרומאי", "אבתריה", "משכינהו", "בקראי", "איגיור", "הדר", "שדר", "גונדא", "דרומאי", "[אחרינא]", "אבתריה", "אמר", "להו", "לא", "תימרו", "ליה", "ולא", "מידי"]
def paragraph3 : List String := ["כי", "הוו", "שקלו", "ואזלו", "אמר", "להו", "אימא", "לכו", "מילתא", "בעלמא", "ניפיורא", "נקט", "נורא", "קמי", "פיפיורא", "פיפיורא", "לדוכסא", "דוכסא", "להגמונא", "הגמונא", "לקומא", "קומא", "מי", "נקט", "נורא", "מקמי", "אינשי", "אמרי", "ליה", "לא", "אמר", "להו", "הקב\"ה", "נקט", "נורא", "קמי", "ישראל", "דכתיב", "(שמות", "יג,", "כא)", "וה'", "הולך", "לפניהם", "יומם", "וגו'", "איגיור", "[כולהו]"]
def paragraph4 : List String := ["הדר", "שדר", "גונדא", "אחרינא", "אבתריה", "אמר", "להו", "לא", "תשתעו", "מידי", "בהדיה", "כי", "נקטי", "ליה", "ואזלי", "חזא", "מזוזתא", "[דמנחא", "אפתחא]", "אותיב", "ידיה", "עלה", "ואמר", "להו", "מאי", "האי", "אמרו", "ליה", "אימא", "לן", "את"]
def paragraph5 : List String := ["אמר", "להו", "מנהגו", "של", "עולם", "מלך", "בשר", "ודם", "יושב", "מבפנים", "ועבדיו", "משמרים", "אותו", "מבחוץ", "ואילו", "הקב\"ה", "עבדיו", "מבפנים", "והוא", "משמרן", "מבחוץ", "שנאמר", "(תהלים", "קכא,", "ח)", "ה'", "ישמר", "צאתך", "ובואך", "מעתה", "ועד", "עולם", "איגיור", "תו", "לא", "שדר", "בתריה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
def arrangement (kingInside : Bool) : Bool × Bool := (kingInside, !kingInside)

def inPassage (p : Person) : Bool :=
  if p = «onkelos» then decide ((words.drop 0).take 1 = ["אונקלוס"]) else
  false


def participant (p : Person) : Bool :=
  if p = «kelonimos-father-of-onkelos» then decide ((paragraph2.drop 1).take 2 = ["בר", "קלונימוס"]) else
  if p = «caesar1» then decide ((paragraph2.drop 4).take 2 = ["שדר", "קיסר"]) else
  false

theorem textualCase (k : Bool) :
    (participant «kelonimos-father-of-onkelos» = true ∧
     participant «caesar1» = true) ∧
    ((inPassage «onkelos» = true ∧
     (words.drop 109).take 5 = ["מלך", "בשר", "ודם", "יושב", "מבפנים"] ∧
     (words.drop 114).take 4 = ["ועבדיו", "משמרים", "אותו", "מבחוץ"] ∧
     (words.drop 120).take 5 = ["עבדיו", "מבפנים", "והוא", "משמרן", "מבחוץ"]) ∧
    ((arrangement k).swap = arrangement (!k))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (participant «kelonimos-father-of-onkelos» = true ∧
     participant «caesar1» = true) ∧
    ((inPassage «onkelos» = true ∧
     (words.drop 0).take 3 = ["אונקלוס", "בר", "קלונימוס"] ∧
     (words.drop 115).take 3 = ["משמרים", "אותו", "מבחוץ"] ∧
     (words.drop 123).take 2 = ["משמרן", "מבחוץ"]) ∧
    ((arrangement true).2 = (arrangement false).1 ∧ arrangement true ≠ arrangement false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnkelosGuardReversal
