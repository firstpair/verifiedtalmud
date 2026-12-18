import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StrandCount
open Catalog
set_option autoImplicit false

def strands (p : Person) (g h t : Nat) := p=«mar-b-rav-ashi» ∧ (0<g ∧ 0<h ∧ t=g-1+h)

def attribution3 : List String := ["בעופות", "שיתסר", "חוטי", "הוו", "אי", "פסיק", "חד", "מינייהו", "טרפה", "אמר", "מר", "בר", "רב", "אשי", "הוה", "קאימנא", "קמיה", "דאבא", "ואייתו", "לקמיה", "עופא", "ובדק", "ואשכח", "ביה", "חמיסר", "הוה", "חד", "דהוה", "שני", "מחבריה", "נפציה", "ואשכח", "תרי"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution3.drop 17).take 1 = ["דאבא"]) else
  false

theorem restore (g h t : Nat) (x : strands «mar-b-rav-ashi» g h t) (y : g=15) : (participant «rav-ashi» = true) ∧
    (t=16 ↔ h=2) := by
  refine ⟨by decide, ?_⟩
  unfold strands at *
  grind

theorem shortfall (g h t : Nat) (x : strands «mar-b-rav-ashi» g h t) (y : t=16) : (participant «rav-ashi» = true) ∧
    (16-g=h-1 ∧ g≤16) := by
  refine ⟨by decide, ?_⟩
  unfold strands at *
  grind

end Talmud.StrandCount
