import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LearningCompany
open Catalog
set_option autoImplicit false

def readings (p : Person) (g f u i : Prop) := p=«rav-ashi» ∧ ((g → f) ∧ (u → i))

def attribution20 : List String := ["רב", "אשי", "אמר", "כל", "האוהב", "ללמוד", "בהמון", "לו", "תבואה", "והיינו", "דא\"ר", "יוסי", "בר'", "חנינא", "מאי", "דכתיב", "(ירמיהו", "נ,", "לו)", "חרב", "אל", "הבדים", "ונואלו", "חרב", "על", "צוארי", "שונאיהם", "של", "ת\"ח", "שיושבין", "ועוסקין", "בתורה", "בד", "בבד", "ולא", "עוד", "אלא", "שמטפשין", "כתיב", "הכא", "ונואלו", "וכתיב", "התם", "(במדבר", "יב,", "יא)", "אשר", "נואלנו", "ולא", "עוד", "אלא", "שחוטאין", "שנאמר", "ואשר", "חטאנו", "ואיבעית", "אימא", "מהכא", "(ישעיהו", "יט,", "יג)", "נואלו", "שרי", "צוען"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((attribution20.drop 11).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «jeremiah» then decide ((attribution20.drop 16).take 1 = ["(ירמיהו"]) else
  if p = «isaiah» then decide ((attribution20.drop 58).take 1 = ["(ישעיהו"]) else
  false

theorem overlap (g f u i : Prop) (x : readings «rav-ashi» g f u i) (h : ¬(f ∧ i)) : (participant «rabbi-yose-b-chanina» = true ∧
     participant «jeremiah» = true ∧
     participant «isaiah» = true) ∧
    (¬(g ∧ u)) := by
  refine ⟨by decide, ?_⟩
  unfold readings at *
  grind

theorem noConverse (g f : Prop) (x : g → f) : (participant «rabbi-yose-b-chanina» = true ∧
     participant «jeremiah» = true ∧
     participant «isaiah» = true) ∧
    (¬readings «rav-ashi» g f True False ∧ readings «rav-ashi» g f True True) := by
  refine ⟨by decide, ?_⟩
  unfold readings at *
  grind

end Talmud.LearningCompany
