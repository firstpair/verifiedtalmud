import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HangingBoundary
open Catalog
set_option autoImplicit false

def permission (who : Person) (w s p : Prop) := who=«rav» ∧ ((s ∧ p → w))

def attribution17 : List String := ["כדבעא", "מיניה", "רבי", "טבלא", "מרב", "מחיצה", "תלויה", "מהו", "שתתיר", "בחורבה", "אמר", "ליה", "אין", "מחיצה", "תלויה", "מתרת", "אלא", "במים", "קל", "הוא", "שהקלו", "חכמים", "במים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-tavla» then decide ((attribution17.drop 2).take 2 = ["רבי", "טבלא"]) else
  false

theorem ruin (w s p : Prop) (x : permission «rav» w s p) (y : ¬w) (z : p) : (participant «rabbi-tavla» = true) ∧
    (¬s) := by
  refine ⟨by decide, ?_⟩
  unfold permission at *
  grind

theorem openCase (w s : Prop) : (participant «rabbi-tavla» = true) ∧
    ((permission «rav» w s True ∧ permission «rav» w s False) ↔ w ∨ ¬s) := by
  refine ⟨by decide, ?_⟩
  unfold permission at *
  grind

end Talmud.HangingBoundary
