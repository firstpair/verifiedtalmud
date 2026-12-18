import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DifferingAppearances
open Catalog

/- SOURCE: Berakhot 17b:9–10.
MODELING: Contrast the two explanations avoiding reversal. The Rabbis’ model looks to public conformity. Shimon ben Gamliel’s model considers credible intent or an ordinary alternative explanation. -/

def rabbis (conforms : Prop) := conforms

def gamliel (p : Person) (credible : Prop) (ordinaryExcuse : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (credible ∨ ordinaryExcuse)

def attribution9 : List String := ["אמר", "רבי", "יוחנן", "מוחלפת", "השיטה", "רב", "שישא", "בריה", "דרב", "אידי", "אמר", "לעולם", "לא", "תחליף", "דרבנן", "אדרבנן", "לא", "קשיא", "ק\"ש", "כיון", "דכ\"ע", "קא", "קרו", "ואיהו", "נמי", "קרי", "לא", "מיחזי", "כיוהרא", "הכא", "כיון", "דכולי", "עלמא", "עבדי", "מלאכה", "ואיהו", "לא", "קא", "עביד", "מיחזי", "כיוהרא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution9.drop 1).take 2 = ["רבי", "יוחנן"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((attribution9.drop 5).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem recitationConcern (conforms : Prop) (credible : Prop) (ordinaryExcuse : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-shesha-b-rav-idi» = true) ∧
    (rabbis conforms ∧ ¬gamliel «rabban-shimon-b-gamliel-(ii)» credible ordinaryExcuse ↔ conforms ∧ ¬credible ∧ ¬ordinaryExcuse) := by
  refine ⟨by decide, ?_⟩
  unfold rabbis gamliel at *
  grind

theorem idleObserver (conforms : Prop) (credible : Prop) (ordinaryExcuse : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-shesha-b-rav-idi» = true) ∧
    (¬conforms → ¬credible → (gamliel «rabban-shimon-b-gamliel-(ii)» credible ordinaryExcuse ∧ ¬rabbis conforms ↔ ordinaryExcuse)) := by
  refine ⟨by decide, ?_⟩
  unfold rabbis gamliel at *
  grind

end Talmud.DifferingAppearances
