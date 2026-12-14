import VerifiedTalmud.Catalog
/-! 88a:21. One who injures them is liable, but they are exempt when they injure. She wrote it to her son Rav Shmuel bar Abba while married to Rabbi Abba; the model gives the son the property when the deed was written to him. -/
namespace Talmud.DeedToRavShmuelBarAbba
open Catalog

def words : List String := ["חרש", "שוטה", "וקטן", "פגיעתן", "רעה:", "אימיה", "דרב", "שמואל", "בר", "אבא", "מהגרוניא", "הות", "נסיבא", "ליה", "לר'", "אבא", "כתבתינהו", "לנכסי", "לרב", "שמואל", "בר", "אבא", "ברה", "בתר", "דשכיבא"]

abbrev injurerLiable (injurerIsMinor victimIsMinor : Bool) := !injurerIsMinor
abbrev sonHolds (deedWritten toSon : Bool) := deedWritten && toSon

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-abba» then decide ((words.drop 18).take 4 = ["לרב", "שמואל", "בר", "אבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-shmuel-b-abba» = true ∧
     (words.drop 0).take 4 = ["חרש", "שוטה", "וקטן", "פגיעתן"]) ∧
    (injurerLiable false v = true ∧ injurerLiable true v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-shmuel-b-abba» = true ∧
     (words.drop 16).take 7 = ["כתבתינהו", "לנכסי", "לרב", "שמואל", "בר", "אבא", "ברה"]) ∧
    (sonHolds true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DeedToRavShmuelBarAbba
