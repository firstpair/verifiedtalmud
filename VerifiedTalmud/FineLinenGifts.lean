import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 59a:16–17. A true flag marks cloth that is rubbed and drawn out. Let n be the size of a nut and h half of it. -/
namespace Talmud.FineLinenGifts
open Catalog

def paragraph16 : List String := ["(מלכים", "ב", "י,", "כב)", "ויאמר", "לאשר", "על", "המלתחה", "הוצא", "לבוש", "לכל", "עובדי", "הבעל", "מאי", "מלתחה", "א\"ר", "אבא", "בר", "יעקב", "א\"ר", "יוחנן", "דבר", "הנמלל", "ונמתח"]
def paragraph17 : List String := ["כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "שיגר", "לו", "בוניים", "בן", "נוניים", "לרבי", "סיבני", "וחומס", "סלסלה", "ומלמלא", "סיבני", "וחומס", "כאמגוזא", "ופלגיה", "דאמגוזא", "סלסלה", "ומלמלא", "כפיסתקא", "ופלגי", "דפיסתקא", "מאי", "מלמלא", "דבר", "הנמלל", "ונמתח"]

def words : List String := paragraph16 ++ paragraph17
abbrev malmala (rubbedAndStretched : Bool) := rubbedAndStretched

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba-b-yaakov» then decide ((words.drop 16).take 3 = ["אבא", "בר", "יעקב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 2 = ["יוחנן", "דבר"]) else
  if p = «rav-dimi» then decide ((words.drop 26).take 2 = ["רב", "דימי"]) else
  if p = «rabi» then decide ((words.drop 35).take 2 = ["לרבי", "סיבני"]) else
  false


def participant (p : Person) : Bool :=
  if p = «bunyam-b-nunyam» then decide ((paragraph17.drop 8).take 3 = ["בוניים", "בן", "נוניים"]) else
  false

theorem textualCase (r : Bool) :
    (participant «bunyam-b-nunyam» = true) ∧
    ((inPassage «rabbi-abba-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 21).take 3 = ["דבר", "הנמלל", "ונמתח"]) ∧
    (malmala r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n h : Nat) :
    (participant «bunyam-b-nunyam» = true) ∧
    ((inPassage «rabbi-abba-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 42).take 3 = ["כאמגוזא", "ופלגיה", "דאמגוזא"]) ∧
    (n = 2 * h → n + h = 3 * h)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FineLinenGifts
