import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 17a:3-7. Zedekiah and Jehoiakim serve as opposite counterexamples to a proposed moral reading of the dispute. The answer shifts to harshness and gentleness.
MODEL: Compare only implications about goodness of ruler and generation. No assignment to the two original disputants.
-/
namespace Talmud.TwoKingsCountermodels
open Catalog

def test (v : Person) (rulerFirst : Prop) := ∀ goodLeader goodGeneration : Prop, ((v=«zedekiah» ∧ goodLeader ∧ ¬goodGeneration) ∨ (v=«jehoiakim» ∧ ¬goodLeader ∧ goodGeneration)) → (rulerFirst ∧ goodLeader → goodGeneration) ∧ (¬rulerFirst ∧ goodGeneration → goodLeader)

def attribution3 : List String := ["(תהלים", "כד,", "ו)", "זה", "דור", "דורשיו", "מבקשי", "פניך", "יעקב", "סלה", "פליגי", "בה", "רבי", "יהודה", "נשיאה", "ורבנן", "חד", "אמר", "דור", "לפי", "פרנס", "וחד", "אמר", "פרנס", "לפי", "דורו"]
def attribution5 : List String := ["דאמר", "רבי", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "מאי", "דכתיב", "(ירמיהו", "כו,", "א)", "בראשית", "ממלכות", "יהויקים", "מלך", "יהודה"]

def participant (p : Person) : Bool :=
  if p = «yehuda-nesia-arakhin-17a» then decide ((attribution3.drop 12).take 3 = ["רבי", "יהודה", "נשיאה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 1).take 2 = ["רבי", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((attribution5.drop 4).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  if p = «jeremiah» then decide ((attribution5.drop 10).take 1 = ["(ירמיהו"]) else
  false

theorem criterion (r : Prop) :
    (participant «yehuda-nesia-arakhin-17a» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «jeremiah» = true) ∧
    (test «zedekiah» r ↔ ¬r) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have k := h True False (by simp)
    grind
  · simp [test,«zedekiah»,«jehoiakim»] <;> grind

theorem boundary (r : Prop) :
    (participant «yehuda-nesia-arakhin-17a» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «jeremiah» = true) ∧
    (test «jehoiakim» r ↔ r) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have k := h False True (by simp)
    grind
  · simp [test,«zedekiah»,«jehoiakim»] <;> grind

end Talmud.TwoKingsCountermodels
