import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PraiseFraction
open Catalog
set_option autoImplicit false

def partialPraise (p : Person) (n t : Nat) := p=«rabbi-elazar-b-pedat» ∧ (2*n<t)

def attribution10 : List String := ["כתיב", "חץ", "חניתו", "וקרינן", "עץ", "חניתו", "אמר", "רבי", "אלעזר", "עדיין", "לא", "הגיענו", "לחצי", "שבחו", "של", "אותו", "רשע", "מכאן", "שאסור", "לספר", "בשבחן", "של", "רשעים", "ולא", "לפתח", "ביה", "כלל", "לאודועי", "שבחיה", "דדוד"]

def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((attribution10.drop 29).take 1 = ["דדוד"]) else
  if p = «goliath» then decide ((attribution10.drop 15).take 2 = ["אותו", "רשע"]) else
  false

theorem remainder (n t : Nat) (h : partialPraise «rabbi-elazar-b-pedat» n t) : (participant «king-david» = true ∧
     participant «goliath» = true) ∧
    (n<t-n ∧ n+1≤t-n) := by
  refine ⟨by decide, ?_⟩
  unfold partialPraise at *
  grind

theorem addition (n t k : Nat) (h : partialPraise «rabbi-elazar-b-pedat» n t) : (participant «king-david» = true ∧
     participant «goliath» = true) ∧
    ((¬partialPraise «rabbi-elazar-b-pedat» (n+k) t ↔ t-2*n≤2*k)) := by
  refine ⟨by decide, ?_⟩
  unfold partialPraise at *
  grind

end Talmud.PraiseFraction
