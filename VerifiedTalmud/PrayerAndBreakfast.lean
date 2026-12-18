import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PrayerAndBreakfast
open Catalog

/- SOURCE: Berakhot 10b:29–30.
MODELING: Compare the eating-before-prayer reading reported by Rabbi Yose son of Rabbi Hanina with the combined description of eating and drinking before prayer. No permission follows from a missing element. -/

def eats (p : Person) (meal : Nat) (prayer : Nat) := p=«rabbi-yose-b-chanina» ∧ meal<prayer

def both (meal : Nat) (drink : Nat) (prayer : Nat) := meal<prayer ∧ drink<prayer

def attribution29 : List String := ["(א\"ר", "יצחק", "א\"ר", "יוחנן)", "וא\"ר", "יוסי", "בר'", "חנינא", "משום", "ראב\"י", "מאי", "דכתיב", "(ויקרא", "יט,", "כו)", "לא", "תאכלו", "על", "הדם", "לא", "תאכלו", "קודם", "שתתפללו", "על", "דמכם"]
def attribution30 : List String := ["(א\"ד)", "א\"ר", "יצחק", "א\"ר", "יוחנן", "א\"ר", "יוסי", "בר'", "חנינא", "משום", "ראב\"י", "כל", "האוכל", "ושותה", "ואח\"כ", "מתפלל", "עליו", "הכתוב", "אומר", "(מלכים", "א", "יד,", "ט)", "ואותי", "השלכת", "אחרי", "גויך", "אל", "תקרי", "גויך", "אלא", "גאיך", "אמר", "הקב\"ה", "לאחר", "שנתגאה", "זה", "קבל", "עליו", "מלכות", "שמים:"]

def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-berakhot» then decide ((attribution29.drop 9).take 1 = ["ראב\"י"]) else
  if p = «rabbi-yitzhak» then decide ((attribution30.drop 2).take 1 = ["יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution30.drop 4).take 1 = ["יוחנן"]) else
  false

theorem narrativeScope (meal : Nat) (drink : Nat) (prayer : Nat) : (participant «eliezer-ben-yaakov-berakhot» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬(eats «rabbi-yose-b-chanina» meal prayer ↔ both meal drink prayer) ↔ meal<prayer ∧ prayer≤drink) := by
  refine ⟨by decide, ?_⟩
  unfold eats both at *
  grind

theorem priorDrink (meal : Nat) (drink : Nat) (prayer : Nat) : (participant «eliezer-ben-yaakov-berakhot» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (drink≤meal → (eats «rabbi-yose-b-chanina» meal prayer ↔ both meal drink prayer)) := by
  refine ⟨by decide, ?_⟩
  unfold eats both at *
  grind

end Talmud.PrayerAndBreakfast
