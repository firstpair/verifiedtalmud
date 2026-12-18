import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 42a:12-13. In the alternate report Rabbi Yose bars additions to a court of twenty-three as to one of seventy-one.
MODEL: Track the extra seats needed by a contrasting proposal to enlarge the smaller panel in pairs.
-/
namespace Talmud.PanelExpansion
open Catalog

def test (v : Person) (start pairs : Nat) := v=«rabbi-yose-b-chalafta» ∧ (start=23 ∨ start=71) ∧ pairs=0

def attribution12 : List String := ["א\"ר", "אחא", "פוטרין", "אותו", "וכן", "א\"ר", "יוחנן", "פוטרין", "אותו", "א\"ל", "רב", "פפא", "לאביי", "וליפטריה", "מעיקרא", "א\"ל", "הכי", "א\"ר", "יוחנן", "כדי", "שלא", "יצאו", "מב\"ד", "מעורבבין"]
def attribution13 : List String := ["איכא", "דאמרי", "א\"ל", "רב", "פפא", "לאביי", "ולמה", "לי", "יוסיפו", "ליפטריה", "מבי", "דינא", "קמא", "אמר", "ליה", "ר'", "יוסי", "קאי", "כוותך", "דתניא", "ר'", "יוסי", "אומר", "כשם", "שאין", "מוסיפין", "על", "ב\"ד", "של", "שבעים", "ואחד", "כך", "אין", "מוסיפין", "על", "ב\"ד", "של", "עשרים", "ושלשה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution12.drop 4).take 3 = ["וכן", "א\"ר", "יוחנן"]) else
  if p = «rav-pappa» then decide ((attribution13.drop 3).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((attribution13.drop 5).take 1 = ["לאביי"]) else
  false

theorem contrast (p : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-pappa» = true ∧
     participant «abaye» = true) ∧
    (23+2*p=71 ↔ p=24 ∧ ¬test «rabbi-yose-b-chalafta» 23 p) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem reachable (p : Nat) (h : test «rabbi-yose-b-chalafta» 23 p) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-pappa» = true ∧
     participant «abaye» = true) ∧
    (¬test «rabbi-yose-b-chalafta» (23+2*p) 1 ∧ 23+2*p<71) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.PanelExpansion
