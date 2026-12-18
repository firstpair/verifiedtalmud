import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CucumberSizes
open Catalog

/- SOURCE: Berakhot 57b:17–18.
MODELING: Rav’s table report and the size distinction. Treat serving as compatible with avoiding harmful items for this proposed reconciliation. -/

def report (p : Person) (served : Prop) := p=rav ∧ served

def caution (served : Prop) (large : Prop) (harmful : Prop) := (large → harmful) ∧ (served → ¬harmful)

def attribution17 : List String := ["תנא", "דבי", "ר'", "ישמעאל", "למה", "נקרא", "שמן", "קשואים", "מפני", "שהן", "קשים", "לגוף", "כחרבות", "איני", "והכתיב", "(בראשית", "כה,", "כג)", "ויאמר", "ה'", "לה", "שני", "גוים", "בבטנך", "אל", "תקרי", "גוים", "אלא", "גיים", "וא\"ר", "יהודה", "אמר", "רב", "אלו", "אנטונינוס", "ורבי", "שלא", "פסק", "משלחנם", "לא", "צנון", "ולא", "חזרת", "ולא", "קשואין", "לא", "בימות", "החמה", "ולא", "בימות", "הגשמים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution17.drop 1).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution17.drop 29).take 2 = ["וא\"ר", "יהודה"]) else
  if p = «antoninus1» then decide ((attribution17.drop 34).take 1 = ["אנטונינוס"]) else
  if p = «rabi» then decide ((attribution17.drop 35).take 1 = ["ורבי"]) else
  false

theorem forcedSize (served : Prop) (large : Prop) (harmful : Prop) : (participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «antoninus1» = true ∧
     participant «rabi» = true) ∧
    (report rav served → caution served large harmful → ¬large) := by
  refine ⟨by decide, ?_⟩
  unfold report caution at *
  grind

theorem needCaution (served : Prop) (large : Prop) (harmful : Prop) : (participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «antoninus1» = true ∧
     participant «rabi» = true) ∧
    (report rav served → (large → harmful) → large → harmful ∧ ¬caution served large harmful) := by
  refine ⟨by decide, ?_⟩
  unfold report caution at *
  grind

end Talmud.CucumberSizes
