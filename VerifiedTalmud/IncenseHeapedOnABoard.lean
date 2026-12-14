import VerifiedTalmud.Catalog
/-! 24a:2–3. The first flag marks food that needs the vessel (or a vessel with a receptacle), the second the Sages’ decree. Without either, the vessel does not combine the contents. Here the first flag marks a board with a receptacle. Rav Naḥman, citing Rabba bar Avuha, says that by Torah law only a receptacle combines. -/
namespace Talmud.IncenseHeapedOnABoard
open Catalog

def paragraph2 : List String := ["ואתו", "רבנן", "וגזרו", "דאע\"ג", "דאינו", "צריך", "לכלי", "כלי", "מצרפו"]
def paragraph3 : List String := ["תינח", "סלת", "קטורת", "ולבונה", "מאי", "איכא", "למימר", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "כגון", "שצברן", "על", "גבי", "קרטבלא", "דאורייתא", "יש", "לו", "תוך", "מצרף", "אין", "לו", "תוך", "אינו", "מצרף", "ואתו", "רבנן", "ותיקנו", "דאע\"ג", "דאין", "לו", "תוך", "מצרף"]

def words : List String := paragraph2 ++ paragraph3
abbrev combines (needsVessel decree : Bool) : Bool := needsVessel || decree

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 17).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 20).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 0).take 3 = ["ואתו", "רבנן", "וגזרו"]) ∧
    (combines false true = true ∧ combines false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 29).take 9 = ["יש", "לו", "תוך", "מצרף", "אין", "לו", "תוך", "אינו", "מצרף"]) ∧
    (combines i false = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IncenseHeapedOnABoard
