import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EruvExceptions
open Catalog

/- SOURCE: Eruvin 85b:11–14.
MODELING: Use the two implications attributed to Judah son of Samuel bar Sheilat with their stated exceptions. Harmless means residence imposes no restriction. -/

def rules (harmless : Prop) (gate : Prop) (air : Prop) (eruv : Prop) (merger : Prop) := (harmless ∧ ¬gate → ¬eruv) ∧ (¬eruv ∧ ¬air → merger)

def attribution11 : List String := ["גמ׳", "אמר", "רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת", "כל", "מקום", "שאמרו", "הדר", "שם", "אינו", "אוסר", "הנותן", "את", "עירובו", "אינו", "עירוב", "חוץ", "מבית", "שער", "דיחיד", "וכל", "מקום", "שאמרו", "חכמים", "אין", "מניחין", "בו", "עירוב", "מניחין", "בו", "שיתוף", "חוץ", "מאויר", "מבוי"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-rav-shmuel-b-shilat» then decide ((attribution11.drop 2).take 7 = ["רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת"]) else
  false

theorem compositeConsequence (harmless : Prop) (gate : Prop) (air : Prop) (eruv : Prop) (merger : Prop) : (participant «rav-yehudah-b-rav-shmuel-b-shilat» = true) ∧
    (rules harmless gate air eruv merger → harmless → ¬gate → ¬air → merger ∧ ¬eruv) := by
  refine ⟨by decide, ?_⟩
  unfold rules at *
  grind

theorem exceptionRecovery (harmless : Prop) (gate : Prop) (air : Prop) (eruv : Prop) (merger : Prop) : (participant «rav-yehudah-b-rav-shmuel-b-shilat» = true) ∧
    (rules harmless gate air eruv merger → harmless → ¬merger → (eruv → gate) ∧ (¬eruv → air)) := by
  refine ⟨by decide, ?_⟩
  unfold rules at *
  grind

end Talmud.EruvExceptions
