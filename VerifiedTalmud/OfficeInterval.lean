import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OfficeInterval
open Catalog
set_option autoImplicit false

/-! SOURCE Horayot 11a:7–11. MODELING keep the questions separate.
No resolution of an open dilemma is supplied. -/
structure Change where
  office : Prop
  differentEnd : Prop
  everIneligible : Prop

def combine (strict : Prop) (c : Change) :=
  ¬c.differentEnd ∧ ¬c.everIneligible ∧ ¬(strict ∧ c.office)

def inquiry (asker respondent : Person) (c : Change) :=
  asker = «rava» ∧ respondent = «rav-nachman-b-yaakov» ∧
  c.office ∧ ¬c.differentEnd ∧ ¬c.everIneligible

def attribution7 : List String := ["אלא", "אמר", "רב", "זביד", "משמיה", "דרבא", "הכא", "במאי", "עסקינן", "כגון", "שאכל", "חצי", "כזית", "חלב", "כשהוא", "הדיוט", "ונתמנה", "והשלימו", "ואח\"כ", "נודע", "לו", "סלקא", "דעתך", "אמינא", "נצטרף", "ונייתי", "כשבה", "או", "שעירה", "קמ\"ל"]
def attribution9 : List String := ["תפשוט", "ליה", "מהא", "דאמר", "עולא", "א\"ר", "יוחנן", "אכל", "חלב", "והפריש", "קרבן", "והמיר", "וחזר", "בו", "הואיל", "ונדחה", "ידחה", "הכי", "השתא", "מומר", "לאו", "בר", "אתויי", "קרבן", "הוא", "האי", "בר", "אתויי", "קרבן", "הוא"]
def attribution10 : List String := ["בעא", "מיניה", "רבי", "זירא", "מרב", "ששת", "אכל", "ספק", "חלב", "כשהוא", "הדיוט", "ונתמנה", "ונודע", "לו", "על", "ספקו", "מהו", "אליבא", "דרבנן", "דאזלי", "בתר", "חטאה", "לא", "תבעי", "לך", "דמייתי", "אשם", "תלוי", "אלא", "כי", "תבעי", "לך", "אליבא", "דרבי", "שמעון"]

def participant (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((attribution7.drop 2).take 2 = ["רב", "זביד"]) else
  if p = «ulla» then decide ((attribution9.drop 4).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution9.drop 6).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((attribution10.drop 33).take 2 = ["דרבי", "שמעון"]) else
  false

theorem exact_case (c : Change) :
    (participant «rav-zevid» = true ∧
     participant «ulla» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((combine False c ∧ ¬combine True c) ↔
      inquiry «rava» «rav-nachman-b-yaakov» c) := by
  refine ⟨by decide, ?_⟩
  simp [combine,inquiry]
  grind

theorem no_decision (c : Change) (h : inquiry «rava» «rav-nachman-b-yaakov» c)
    (decideByOffice : Prop) : (participant «rav-zevid» = true ∧
     participant «ulla» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (combine decideByOffice c ↔ ¬decideByOffice) := by
  refine ⟨by decide, ?_⟩
  unfold inquiry at h
  unfold combine
  grind

theorem ineligibility_cannot_separate (c : Change) (h : c.everIneligible) (a b : Prop) :
    (participant «ulla» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (combine a c ↔ combine b c) := by
  refine ⟨by decide, ?_⟩
  simp [combine,h]

def doubt (asker respondent : Person) (statusChanged offeringChanged : Prop) :=
  asker = «rav-zera» ∧ respondent = «rav-sheshet» ∧ statusChanged ∧ ¬offeringChanged

theorem second_test (changed kind : Prop) (k : kind → changed) :
    (participant «shimon-bar-yochai» = true) ∧
    (((¬changed ↔ ¬kind) ↔ ¬doubt «rav-zera» «rav-sheshet» changed kind)) := by
  refine ⟨by decide, ?_⟩
  simp [doubt]
  grind

end Talmud.OfficeInterval
