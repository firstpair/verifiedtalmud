import VerifiedTalmud.Catalog
/-! 113a:5–7. The first flag records that the permitted thing is confused with a forbidden one, the second that it is itself forbidden. For the Rabbis a rope is confused with a rope but a bow is not confused with a knot; for Rabbi Yehuda a bow is itself a knot. The first flag marks a rope brought from the house, the second a weaver’s rope. The baraita forbids an ordinary rope; Rav permits a weaver’s rope, which will be untied. -/
namespace Talmud.WeaversRopeAndBow
open Catalog

def paragraph5 : List String := ["קשיא", "דר'", "יהודה", "אדרבי", "יהודה", "קשיא", "דרבנן", "אדרבנן"]
def paragraph6 : List String := ["דרבנן", "אדרבנן", "לא", "קשיא", "חבל", "בחבל", "מיחלף", "עניבה", "בקשירה", "לא", "מיחלפא", "דר'", "יהודה", "אדרבי", "יהודה", "לא", "קשיא", "התם", "לא", "משום", "דמיחלפא", "עניבה", "בקשירה", "אלא", "עניבה", "גופה", "קשירה", "היא"]
def paragraph7 : List String := ["א\"ר", "אבא", "אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "מביא", "אדם", "חבל", "מתוך", "ביתו", "וקושרו", "בפרה", "ובאיבוס", "איתיביה", "רבי", "אחא", "אריכא", "דהוא", "רבי", "אחא", "בר", "פפא", "לרבי", "אבא", "חבל", "שבאיבוס", "קושרו", "בפרה", "ושבפרה", "קושרו", "באיבוס", "ובלבד", "שלא", "יביא", "חבל", "מתוך", "ביתו", "ויקשור", "בפרה", "ובאיבוס", "התם", "חבל", "דעלמא", "הכא", "חבל", "דגרדי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev decreed (confusedWithForbidden itselfForbidden : Bool) := confusedWithForbidden || itselfForbidden
abbrev mayTie (broughtFromHouse weaversRope : Bool) := weaversRope || !broughtFromHouse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 3 = ["אדרבי", "יהודה", "קשיא"]) else
  if p = «rabbi-abba» then decide ((words.drop 37).take 4 = ["אבא", "אמר", "רב", "חייא"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 39).take 4 = ["רב", "חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 42).take 4 = ["אשי", "אמר", "רב", "מביא"]) else
  if p = «rebbi-ahai-b-pappaios» then decide ((words.drop 58).take 4 = ["רבי", "אחא", "בר", "פפא"]) else
  false

theorem textualCase (c i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rebbi-ahai-b-pappaios» = true ∧
     (words.drop 12).take 7 = ["חבל", "בחבל", "מיחלף", "עניבה", "בקשירה", "לא", "מיחלפא"]) ∧
    (decreed false false = false ∧ decreed true i = true ∧ decreed c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rebbi-ahai-b-pappaios» = true ∧
     (words.drop 80).take 6 = ["התם", "חבל", "דעלמא", "הכא", "חבל", "דגרדי"]) ∧
    (mayTie true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WeaversRopeAndBow
