import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 29a:8–9. Once dawn was announced, so the day’s service was not done at night. The first flag marks night, the second a rite of the day such as pinching a bird’s neck or taking a handful of a meal offering; done at night it is burned. -/
namespace Talmud.RitesOfTheDayAtNight
open Catalog

def paragraph8 : List String := ["הכי", "קאמר", "וביום", "הכפורים", "כי", "אמר", "ברק", "ברקאי", "הורידו", "כ\"ג", "לבית", "הטבילה"]
def paragraph9 : List String := ["תני", "אבוה", "דרבי", "אבין", "לא", "זו", "בלבד", "אמרו", "אלא", "אף", "מליקת", "העוף", "וקמיצת", "מנחה", "בלילה", "תשרף", "בשלמא", "עולת", "העוף", "מאי", "דהוה", "הוה", "אלא", "קומץ"]

def words : List String := paragraph8 ++ paragraph9
abbrev disqualified (atNight dayRite : Bool) := atNight && dayRite

def inPassage (p : Person) : Bool :=
  if p = «father-of-rabbi-avin» then decide ((words.drop 13).take 3 = ["אבוה", "דרבי", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «father-of-rabbi-avin» = true ∧
     (words.drop 4).take 5 = ["כי", "אמר", "ברק", "ברקאי", "הורידו"]) ∧
    (disqualified false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «father-of-rabbi-avin» = true ∧
     (words.drop 21).take 7 = ["אף", "מליקת", "העוף", "וקמיצת", "מנחה", "בלילה", "תשרף"]) ∧
    (disqualified true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RitesOfTheDayAtNight
