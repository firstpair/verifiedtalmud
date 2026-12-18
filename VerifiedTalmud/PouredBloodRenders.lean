import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36b:10. A true flag marks blood poured out like water. Assume, with the derivation, that sacrificial blood is not poured out like water. -/
namespace Talmud.PouredBloodRenders
open Catalog

def words : List String := ["אילימא", "דאתכשר", "בדם", "והאמר", "רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "מנין", "לדם", "קדשים", "שאינו", "מכשיר", "שנאמר", "לא", "תאכלנו", "על", "הארץ", "תשפכנו", "כמים", "דם", "הנשפך", "כמים", "מכשיר", "שאינו", "נשפך", "כמים", "אינו", "מכשיר"]

abbrev renders (poured : Bool) := poured
abbrev pouredOut (sacrificial : Bool) := !sacrificial

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 5).take 3 = ["חייא", "בר", "אבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 22).take 9 = ["דם", "הנשפך", "כמים", "מכשיר", "שאינו", "נשפך", "כמים", "אינו", "מכשיר"]) ∧
    (renders p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 10).take 5 = ["מנין", "לדם", "קדשים", "שאינו", "מכשיר"]) ∧
    (renders (pouredOut s) = false ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PouredBloodRenders
