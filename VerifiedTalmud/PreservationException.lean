import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PreservationException
open Catalog

/- SOURCE: Temurah 14b:4–5.
MODELING: Compare the writing restriction and a possible extension from Yohanan and Lakish’s preservation rationale. Keep the proposed novel-material exception conditional. -/

def ordinary (oral : Prop) := ¬oral

def proposed (p : Person) (oral : Prop) (risk : Prop) (newMatter : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬oral ∨ (risk ∧ newMatter))

def attribution4 : List String := ["ותנא", "דבי", "רבי", "ישמעאל", "כתוב", "לך", "את", "הדברים", "האלה", "אלה", "אתה", "כותב", "אבל", "אין", "אתה", "כותב", "הלכות"]
def attribution5 : List String := ["אמרי", "דלמא", "מילתא", "חדתא", "שאני", "דהא", "רבי", "יוחנן", "ור\"ל", "מעייני", "בסיפרא", "דאגדתא", "בשבתא", "ודרשי", "הכי", "(תהלים", "קיט,", "קכו)", "עת", "לעשות", "לה'", "הפרו", "תורתך", "אמרי", "מוטב", "תיעקר", "תורה", "ואל", "תשתכח", "תורה", "מישראל"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution4.drop 1).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution5.drop 8).take 1 = ["ור\"ל"]) else
  false

theorem exceptionalCases (oral : Prop) (risk : Prop) (newMatter : Prop) : (participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (proposed «rabbi-yochanan-b-napacha» oral risk newMatter ∧ ¬ordinary oral ↔ oral ∧ risk ∧ newMatter) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary proposed at *
  grind

theorem noBlanketLicense (oral : Prop) (risk : Prop) (newMatter : Prop) : (participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (¬newMatter ∨ ¬risk → (proposed «rabbi-yochanan-b-napacha» oral risk newMatter ↔ ordinary oral)) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary proposed at *
  grind

end Talmud.PreservationException
