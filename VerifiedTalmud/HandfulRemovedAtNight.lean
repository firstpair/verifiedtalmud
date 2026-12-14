import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 100a:11–13. A bird burnt offering pinched at night and a meal offering whose handful was removed at night go out to be burned. The flags say the rite was at night and that service vessels sanctify even out of their time. He holds that service vessels sanctify even out of their time, so the handful is consecrated and disqualified. Without that rule it could be returned, as the Gemara’s question assumes. -/
namespace Talmud.HandfulRemovedAtNight
open Catalog

def paragraph11 : List String := ["תני", "אבוה", "דר'", "אבין", "לא", "זו", "בלבד", "אלא", "אפילו", "עולת", "העוף", "שנמלקה", "בלילה", "ומנחה", "שנקמצה", "בלילה", "תצא", "לבית", "השריפה"]
def paragraph12 : List String := ["בשלמא", "עולת", "העוף", "משום", "דלא", "אפשר", "לאהדורה", "אלא", "מנחה", "אפשר", "דמהדר", "קומץ", "לדוכתיה", "וקמיץ", "ביממא"]
def paragraph13 : List String := ["הוא", "תני", "לה", "והוא", "אמר", "לה", "כלי", "שרת", "מקדשין", "שלא", "בזמנן"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev mustBurn (atNight vesselsSanctifyOutOfTime : Bool) : Bool := atNight && vesselsSanctifyOutOfTime

def inPassage (p : Person) : Bool :=
  if p = «father-of-rabbi-avin» then decide ((words.drop 0).take 4 = ["תני", "אבוה", "דר'", "אבין"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «father-of-rabbi-avin» = true ∧
     (words.drop 8).take 11 = ["אפילו", "עולת", "העוף", "שנמלקה", "בלילה", "ומנחה", "שנקמצה", "בלילה", "תצא", "לבית", "השריפה"]) ∧
    (mustBurn true true = true ∧ mustBurn false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «father-of-rabbi-avin» = true ∧
     (words.drop 40).take 5 = ["כלי", "שרת", "מקדשין", "שלא", "בזמנן"]) ∧
    (mustBurn true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandfulRemovedAtNight
