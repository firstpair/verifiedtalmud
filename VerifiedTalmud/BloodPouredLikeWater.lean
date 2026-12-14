import VerifiedTalmud.Catalog
/-! 22b:1. The flags record whether the blood is poured out like water and whether it is the blood of consecrated animals. Blood poured like water enables; consecrated blood, which is not poured like water, does not. The same definition. Blood that is not poured out like water never enables, whatever else holds of it. -/
namespace Talmud.BloodPouredLikeWater
open Catalog

def words : List String := ["ולחזקיה", "למאי", "הלכתא", "איתקש", "דם", "למים", "לכדר'", "חייא", "בר", "אבא", "דאמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "מנין", "לדם", "קדשים", "שאינו", "מכשיר", "שנאמר", "(דברים", "יב,", "כד)", "לא", "תאכלנו", "על", "הארץ", "תשפכנו", "כמים", "דם", "שנשפך", "כמים", "מכשיר", "שאינו", "נשפך", "כמים", "אינו", "מכשיר"]

abbrev enables (pouredLikeWater consecrated : Bool) := pouredLikeWater && !consecrated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 11).take 4 = ["ר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 1 = ["ולחזקיה"]) else
  false

theorem textualCase (p c : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 32).take 4 = ["דם", "שנשפך", "כמים", "מכשיר"]) ∧
    (enables p c = true ↔ p = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (p c : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 36).take 5 = ["שאינו", "נשפך", "כמים", "אינו", "מכשיר"]) ∧
    (enables false c = false ∧ enables p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.BloodPouredLikeWater
