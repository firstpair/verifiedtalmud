import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DelayedPossession
open Catalog
set_option autoImplicit false

def payment (s d : Prop) := (s ∧ ¬d)

def attribution8 : List String := ["אמר", "רב", "חנן", "בר", "רב", "חסדא", "לא", "קשיא", "הא", "דאמר", "לה", "הבעלי", "לי", "בטלה", "זה", "הא", "דאמר", "לה", "הבעלי", "לי", "בטלה", "סתם"]

def participant (p : Person) : Bool :=
  if p = «rav-hanan-b-rav-hisda» then decide ((attribution8.drop 0).take 6 = ["אמר", "רב", "חנן", "בר", "רב", "חסדא"]) else
  false

theorem specific (s d : Prop) (h : ¬payment s d) (k : s) : (participant «rav-hanan-b-rav-hisda» = true) ∧
    (d ∧ payment s False) := by
  refine ⟨by decide, ?_⟩
  unfold payment at *
  grind

theorem late (s d : Prop) : (participant «rav-hanan-b-rav-hisda» = true) ∧
    ((payment s False ∧ ¬payment s d) ↔ s ∧ d) := by
  refine ⟨by decide, ?_⟩
  unfold payment at *
  grind

end Talmud.DelayedPossession
