import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PriorDedication
open Catalog
set_option autoImplicit false

/- Rav Oshaya asks whether physical removal and prior dedication
   give the same answer. True means barred by the payment rule. -/
def alternatives (asker : Person) (extant dedicated barred : Prop) :=
  asker = «rabbi-oshaya» ∧
    ((barred ↔ extant) ∨ (barred ↔ extant ∧ ¬dedicated))

def attribution4 : List String := ["בעי", "רב", "אושעיא", "קדמה", "והקדישתו", "מאי", "תפשוט", "ליה", "מדרבי", "אלעזר", "דאמר", "רבי", "אלעזר", "קדמה", "והקריבתו", "הקריבתו", "היא", "דהא", "ליתיה", "בשעת", "ביאה", "אבל", "הקדישתו", "אסור"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution4.drop 10).take 3 = ["דאמר", "רבי", "אלעזר"]) else
  false

theorem separation (e d : Prop) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    (alternatives «rabbi-oshaya» e d True ∧ alternatives «rabbi-oshaya» e d False
      ↔ e ∧ d) := by
  refine ⟨by decide, ?_⟩
  unfold alternatives
  grind

theorem consensus (e d b : Prop) (h : alternatives «rabbi-oshaya» e d b)
    (gone : ¬e) : (participant «rabbi-elazar-b-pedat» = true) ∧
    (¬b) := by
  refine ⟨by decide, ?_⟩
  unfold alternatives at h
  grind

theorem inference_fails :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    (¬∀ e d, alternatives «rabbi-oshaya» e d False → ¬e) := by
  refine ⟨by decide, ?_⟩
  intro rule
  exact rule True True ⟨rfl,.inr (by simp)⟩ trivial

end Talmud.PriorDedication
