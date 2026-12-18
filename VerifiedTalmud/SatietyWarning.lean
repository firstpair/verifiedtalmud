import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SatietyWarning
open Catalog
set_option autoImplicit false

def sequence (p : Person) (s h f : Prop) := p=«rav-sheshet» ∧ ((s → h) ∧ (h → f))

def attribution12 : List String := ["אמר", "רב", "אחא", "בריה", "דרב", "הונא", "אמר", "רב", "ששת", "היינו", "דאמרי", "אינשי", "מלי", "כריסיה", "זני", "בישי", "שנאמר", "(הושע", "יג,", "ו)", "כמרעיתם", "וישבעו", "שבעו", "וירם", "לבם", "על", "כן", "שכחוני", "רב", "נחמן", "אמר", "מהכא", "(דברים", "ח,", "יד)", "ורם", "לבבך", "ושכחת", "את", "ה'", "ורבנן", "אמרי", "מהכא", "(דברים", "לא,", "כ)", "ואכל", "ושבע", "ודשן", "ופנה"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-rav-huna» then decide ((attribution12.drop 1).take 5 = ["רב", "אחא", "בריה", "דרב", "הונא"]) else
  if p = «hoshea-(the-prophet)» then decide ((attribution12.drop 17).take 1 = ["(הושע"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution12.drop 28).take 2 = ["רב", "נחמן"]) else
  false

theorem warning (s h f : Prop) (x : sequence «rav-sheshet» s h f) : (participant «rav-aha-b-rav-huna» = true ∧
     participant «hoshea-(the-prophet)» = true ∧
     participant «rav-nachman-b-yaakov» = true) ∧
    ((s → f) ∧ (¬f → ¬s ∧ ¬h)) := by
  refine ⟨by decide, ?_⟩
  unfold sequence at *
  grind

theorem weaker (s f : Prop) : (participant «rav-aha-b-rav-huna» = true ∧
     participant «hoshea-(the-prophet)» = true ∧
     participant «rav-nachman-b-yaakov» = true) ∧
    ((sequence «rav-sheshet» s True f ∨ sequence «rav-sheshet» s False f) ↔ (s → f)) := by
  refine ⟨by decide, ?_⟩
  unfold sequence at *
  grind

end Talmud.SatietyWarning
