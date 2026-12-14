import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 123a:4–5. The flags mark a vessel for prohibited use and its use already made. Even Beit Hillel, who allow taking it to cut meat for the Festival, agree it may not be moved afterward. The flags mark an owner particular about the tool and a place set aside for it. Rav Ḥinnana bar Shelamya, citing Rav: all agree, since the owner keeps them in a fixed place; so Rabba gave up answering in the name of Rabbi Neḥemya. -/
namespace Talmud.LaunderersPinsKeptInPlace
open Catalog

def paragraph4 : List String := ["איתיביה", "(ב\"ש", "אומרים", "אין", "נוטלין", "את", "העלי", "לקצב", "עליו", "בשר", "וב\"ה", "מתירין)", "ושוין", "שאם", "קצב", "עליו", "בשר", "שאסור", "לטלטלו"]
def paragraph5 : List String := ["סבר", "לשנויי", "ליה", "כר'", "נחמיה", "כיון", "דשמעה", "להא", "דאמר", "רב", "חיננא", "בר", "שלמיא", "משמיה", "דרב", "הכל", "מודים", "בסיכי", "זיירי", "ומזורי", "דכיון", "דקפיד", "עלייהו", "מייחד", "להו", "מקום", "ה\"נ", "מייחד", "להו", "מקום"]

def words : List String := paragraph4 ++ paragraph5
abbrev movable (prohibitedUse alreadyUsed : Bool) := !(prohibitedUse && alreadyUsed)
abbrev setAside (particular fixedPlace : Bool) := particular && fixedPlace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 23).take 1 = ["נחמיה"]) else
  if p = «rav-hinnana-b-shelamya» then decide ((words.drop 28).take 4 = ["רב", "חיננא", "בר", "שלמיא"]) else
  if p = «rav» then decide ((words.drop 32).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rav-hinnana-b-shelamya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 7 = ["ושוין", "שאם", "קצב", "עליו", "בשר", "שאסור", "לטלטלו"]) ∧
    (movable true true = false ∧ movable false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rav-hinnana-b-shelamya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 34).take 5 = ["הכל", "מודים", "בסיכי", "זיירי", "ומזורי"]) ∧
    (setAside true true = true ∧ setAside false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LaunderersPinsKeptInPlace
