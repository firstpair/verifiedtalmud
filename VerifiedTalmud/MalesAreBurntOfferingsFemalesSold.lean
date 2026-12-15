import VerifiedTalmud.Catalog
/-! 151a:2–3. The first flag says the animal is male, the second that it is fit for the altar. Males are offered as burnt offerings; females are sold for peace offerings. The Gemara cites this to show that animals are called property. The first flag says the item is a pair of phylacteries, the second that he consecrated all his property. Their value is assessed for him, so phylacteries are property; the case of a Torah scroll is left unresolved. -/
namespace Talmud.MalesAreBurntOfferingsFemalesSold
open Catalog

def paragraph2 : List String := ["בהמה", "איקרי", "נכסי", "דתנן", "המקדיש", "נכסיו", "והיתה", "בהן", "בהמה", "ראויה", "לגבי", "מזבח", "זכרים", "עולות", "ונקבות", "ימכרו", "לצרכי", "זבחי", "שלמים", "עופות", "איקרי", "נכסי", "דתנן", "המקדיש", "נכסיו", "והיו", "בהן", "דברים", "הראויין", "לגבי", "מזבח", "יינות", "שמנים", "ועופות"]
def paragraph3 : List String := ["תפלין", "איקרי", "נכסי", "דתנן", "המקדיש", "נכסיו", "מעלין", "לו", "תפלין", "איבעיא", "להו", "ספר", "תורה", "מאי", "כיון", "דלא", "מזדבן", "דאסור", "לזבוניה", "לאו", "נכסי", "הוא", "או", "דלמא", "כיון", "דמזדבן", "ללמוד", "תורה", "ולישא", "אשה", "נכסי", "הוא", "תיקו"]

def words : List String := paragraph2 ++ paragraph3
abbrev burntOffering (male fitForAltar : Bool) : Bool := male && fitForAltar
abbrev tefillinAssessed (tefillin consecratedAll : Bool) : Bool := tefillin && consecratedAll

theorem textualCase (a b : Bool) :
    ((words.drop 12).take 7 = ["זכרים", "עולות", "ונקבות", "ימכרו", "לצרכי", "זבחי", "שלמים"]) ∧
    (burntOffering a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    ((words.drop 38).take 5 = ["המקדיש", "נכסיו", "מעלין", "לו", "תפלין"]) ∧
    (tefillinAssessed true true = true ∧ tefillinAssessed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MalesAreBurntOfferingsFemalesSold
