import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DesignationEnd
open Catalog
set_option autoImplicit false

def status (p : Person) (h t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (t<h)

def attribution4 : List String := ["אמר", "רבא", "בר", "רב", "אדא", "אמר", "רב", "יצחק", "אין", "מוקצה", "אסור", "אלא", "עד", "שיעבדו", "עולא", "א\"ר", "יוחנן", "עד", "שימסרוהו", "לכומרי", "עבודת", "כוכבים"]

def participant (p : Person) : Bool :=
  if p = «rava-bar-rav-adda» then decide ((attribution4.drop 1).take 4 = ["רבא", "בר", "רב", "אדא"]) else
  if p = «rabbi-yitzhak» then decide ((attribution4.drop 6).take 2 = ["רב", "יצחק"]) else
  if p = «ulla» then decide ((attribution4.drop 14).take 1 = ["עולא"]) else
  false

theorem dispute (h t w : Nat) : (participant «rava-bar-rav-adda» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «ulla» = true) ∧
    ((¬status «rabbi-yochanan-b-napacha» h t ∧ t<w) ↔ h≤t ∧ t<w) := by
  refine ⟨by decide, ?_⟩
  unfold status at *
  grind

theorem test (h w : Nat) (x : h≤w) : (participant «rava-bar-rav-adda» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «ulla» = true) ∧
    ((¬status «rabbi-yochanan-b-napacha» h h ∧ h<w) ↔ h≠w) := by
  refine ⟨by decide, ?_⟩
  unfold status at *
  grind

end Talmud.DesignationEnd
