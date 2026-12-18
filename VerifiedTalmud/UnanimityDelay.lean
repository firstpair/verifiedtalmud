import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UnanimityDelay
open Catalog
set_option autoImplicit false

def deliberation (u d c : Prop) := ((u → ¬d) ∧ (c → d))

def attribution20 : List String := ["אמר", "רב", "כהנא", "סנהדרי", "שראו", "כולן", "לחובה", "פוטרין", "אותו", "מ\"ט", "כיון", "דגמירי", "הלנת", "דין", "למעבד", "ליה", "זכותא", "והני", "תו", "לא", "חזו", "ליה"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution20.drop 1).take 2 = ["רב", "כהנא"]) else
  false

theorem bar (u d c : Prop) (x : deliberation u d c) : (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((u → ¬c) ∧ (c → ¬u)) := by
  refine ⟨by decide, ?_⟩
  unfold deliberation at *
  grind

theorem converse (d : Prop) : (participant «rav-kahana-unspecified-bavli» = true) ∧
    (deliberation False d False ∧ (deliberation False d True ↔ d)) := by
  refine ⟨by decide, ?_⟩
  unfold deliberation at *
  grind

end Talmud.UnanimityDelay
