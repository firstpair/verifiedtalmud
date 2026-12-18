import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AnonymousTransmissionChoice
open Catalog

/- SOURCE: Bava Kamma 61a:2–4.
MODELING: On the proposed second explanation of David's action distinguish not citing the messengers personally from preserving the ruling as received tradition. -/

def practice (p : Person) (personal : Prop) (traditional : Prop) := p=«king-david» ∧ ¬personal ∧ traditional

def channels (personal : Prop) (traditional : Prop) (transmitted : Prop) := transmitted ↔ personal ∨ traditional

def attribution3 : List String := ["דלא", "אמרינהו", "משמייהו", "אמר", "כך", "מקובלני", "מבית", "דינו", "של", "שמואל", "הרמתי", "כל", "המוסר", "עצמו", "למות", "על", "דברי", "תורה", "אין", "אומרים", "דבר", "הלכה", "משמו"]

def participant (p : Person) : Bool :=
  if p = «samuel-(prophet)» then decide ((attribution3.drop 9).take 2 = ["שמואל", "הרמתי"]) else
  false

theorem preservationWithoutAttribution (personal : Prop) (traditional : Prop) (transmitted : Prop) : (participant «samuel-(prophet)» = true) ∧
    (practice «king-david» personal traditional → channels personal traditional transmitted → transmitted ∧ ¬(transmitted → personal)) := by
  refine ⟨by decide, ?_⟩
  unfold practice channels at *
  grind

theorem recoveringTheChannel (personal : Prop) (traditional : Prop) (transmitted : Prop) : (participant «samuel-(prophet)» = true) ∧
    (channels personal traditional transmitted → transmitted → (practice «king-david» personal traditional ↔ ¬personal)) := by
  refine ⟨by decide, ?_⟩
  unfold practice channels at *
  grind

end Talmud.AnonymousTransmissionChoice
