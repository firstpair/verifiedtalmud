import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NarrowAlleyReports
open Catalog

/- SOURCE: Eruvin 12a:5.
MODELING: Compare the two reported readings of the schools' agreement, taking the student's account as requiring at least one device. Retain the strict width cutoff and leave other widths unclassified. -/

def noDevice (p : Person) (width : Nat) (unitSize : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ width<4*unitSize

def oneDevice (width : Nat) (unitSize : Nat) (post : Prop) (beam : Prop) := width<4*unitSize ∧ (post ∨ beam)

def attribution5 : List String := ["אמר", "מר", "אמר", "רבן", "שמעון", "בן", "גמליאל", "לא", "נחלקו", "ב\"ש", "וב\"ה", "על", "מבוי", "שפחות", "מארבע", "אמות", "שאינו", "צריך", "כלום", "והא", "אנן", "תנן", "משום", "רבי", "ישמעאל", "אמר", "תלמיד", "אחד", "לפני", "ר\"ע", "לא", "נחלקו", "ב\"ש", "וב\"ה", "על", "מבוי", "שהוא", "פחות", "מארבע", "אמות", "שהוא", "ניתר", "או", "בלחי", "או", "בקורה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution5.drop 23).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((attribution5.drop 29).take 1 = ["ר\"ע"]) else
  false

theorem unmarkedAlley (width : Nat) (unitSize : Nat) (post : Prop) (beam : Prop) : (participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-akiva» = true) ∧
    (noDevice «rabban-shimon-b-gamliel-(ii)» width unitSize ∧ ¬oneDevice width unitSize post beam ↔ width<4*unitSize ∧ ¬post ∧ ¬beam) := by
  refine ⟨by decide, ?_⟩
  unfold noDevice oneDevice at *
  grind

theorem finalNarrowWidth (width : Nat) (unitSize : Nat) (post : Prop) (beam : Prop) : (participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-akiva» = true) ∧
    (noDevice «rabban-shimon-b-gamliel-(ii)» width unitSize → ¬oneDevice width unitSize post beam → ¬noDevice «rabban-shimon-b-gamliel-(ii)» (width+1) unitSize → width+1=4*unitSize ∧ ¬post ∧ ¬beam) := by
  refine ⟨by decide, ?_⟩
  unfold noDevice oneDevice at *
  grind

end Talmud.NarrowAlleyReports
