import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.QuotaDefense
open Catalog
set_option autoImplicit false

def similar (p : Person) (u q : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (u ∧ ¬q)

def attribution8 : List String := ["א\"ל", "רבי", "אליעזר", "אימורי", "ציבור", "יוכיחו", "שהן", "מותרין", "לשמן", "והשוחט", "לשמן", "חייב", "אמר", "לו", "רבי", "יהושע", "לא", "אם", "אמרת", "באימורי", "ציבור", "שכן", "יש", "להן", "קצבה", "תאמר", "בפסח", "שאין", "לו", "קצבה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution8.drop 0).take 3 = ["א\"ל", "רבי", "אליעזר"]) else
  false

theorem limit (u : Prop) : (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (¬ similar «rabbi-yehoshua-b-hananyah» u True ∧ (similar «rabbi-yehoshua-b-hananyah» u False ↔ u)) := by
  refine ⟨by decide, ?_⟩
  unfold similar at *
  grind

theorem both (u q : Prop) : (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((¬ similar «rabbi-yehoshua-b-hananyah» u q ∧ similar «rabbi-yehoshua-b-hananyah» True q) ↔ ¬u ∧ ¬q) := by
  refine ⟨by decide, ?_⟩
  unfold similar at *
  grind

end Talmud.QuotaDefense
