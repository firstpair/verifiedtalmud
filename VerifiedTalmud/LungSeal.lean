import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LungSeal
open Catalog
set_option autoImplicit false

def sealing (p : Person) (s a c : Prop) := p=«rav-nachman-b-yaakov» ∧ ((c → s) ∧ (c → a))

def attribution8 : List String := ["גופא", "אמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "ריאה", "שנקבה", "ודופן", "סותמתה", "כשרה", "אמר", "רבינא", "והוא", "דסביך", "בבשרא", "אמר", "ליה", "רב", "יוסף", "לרבינא", "ואי", "לא", "סביך", "מאי", "טרפה", "אלמא", "אמרינן", "נקובה", "היא", "אי", "הכי", "כי", "סביך", "נמי"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((attribution8.drop 2).take 4 = ["רב", "יוסף", "בר", "מניומי"]) else
  if p = «ravina-unspecified» then decide ((attribution8.drop 15).take 1 = ["רבינא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((attribution8.drop 21).take 3 = ["רב", "יוסף", "לרבינא"]) else
  false

theorem restriction (s a c : Prop) (h : sealing «rav-nachman-b-yaakov» s a c) (_x : s) : (participant «rav-yosef-bar-minyumi» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    ((¬a → ¬c) ∧ sealing «rav-nachman-b-yaakov» s True c) := by
  refine ⟨by decide, ?_⟩
  unfold sealing at *
  grind

theorem difference (s a : Prop) : (participant «rav-yosef-bar-minyumi» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    ((sealing «rav-nachman-b-yaakov» s a True ↔ s) ↔ (s → a)) := by
  refine ⟨by decide, ?_⟩
  unfold sealing at *
  grind

end Talmud.LungSeal
