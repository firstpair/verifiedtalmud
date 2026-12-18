import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GatheringIntent
open Catalog
set_option autoImplicit false

def prohibit (p : Person) (a t : Prop) := p=«rava» ∧ (a ∨ t)

def attribution12 : List String := ["אמר", "רבא", "אמר", "עולא", "כגון", "שבצרן", "מתחלה", "לכך"]

def participant (p : Person) : Bool :=
  if p = «ulla» then decide ((attribution12.drop 3).take 1 = ["עולא"]) else
  false

theorem grapes (a t : Prop) (k : ¬a) : (participant «ulla» = true) ∧
    (prohibit «rava» a t ↔ t) := by
  refine ⟨by decide, ?_⟩
  unfold prohibit at *
  grind

theorem diagnostic (a t : Prop) (h : prohibit «rava» a t) (k : ¬prohibit «rava» a False) : (participant «ulla» = true) ∧
    (t ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold prohibit at *
  grind

end Talmud.GatheringIntent
