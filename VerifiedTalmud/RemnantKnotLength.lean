import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RemnantKnotLength
open Catalog

/- SOURCE: Menachot 39a:3–5.
MODELING: Use an abstract positive length needed for a knot. Rav's root-severance rule rules out zero. The reply to Rava supplies the stronger remnant criterion. -/

def rootTest (p : Person) (length : Nat) := p=rav ∧ 0<length

def enough (length : Nat) (knot : Nat) := knot≤length

def attribution3 : List String := ["אמר", "רבה", "בר", "רב", "אדא", "אמר", "רב", "אדא", "אמר", "רב", "אם", "נפסק", "החוט", "מעיקרו", "פסולה", "יתיב", "רב", "נחמן", "וקא", "אמר", "להא", "שמעתא", "איתיביה", "רבא", "לרב", "נחמן", "במה", "דברים", "אמורים", "בתחילתו", "אבל", "סופו", "שיריו", "וגרדומיו", "כל", "שהוא"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-rav-adda» then decide ((attribution3.drop 1).take 4 = ["רבה", "בר", "רב", "אדא"]) else
  if p = «rav-adda-menachot-39a» then decide ((attribution3.drop 5).take 3 = ["אמר", "רב", "אדא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution3.drop 15).take 3 = ["יתיב", "רב", "נחמן"]) else
  if p = «rava» then decide ((attribution3.drop 23).take 1 = ["רבא"]) else
  false

theorem strongerCriterion (length : Nat) (knot : Nat) : (participant «rabbah-b-rav-adda» = true ∧
     participant «rav-adda-menachot-39a» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rava» = true) ∧
    (0<knot → (enough length knot → rootTest rav length) ∧ (rootTest rav length ∧ ¬enough length knot ↔ 0<length ∧ length<knot)) := by
  refine ⟨by decide, ?_⟩
  unfold rootTest enough at *
  grind

theorem maximumAdditionalLoss (length : Nat) (knot : Nat) (removed : Nat) : (participant «rabbah-b-rav-adda» = true ∧
     participant «rav-adda-menachot-39a» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rava» = true) ∧
    (0<knot → enough length knot → (enough (length-removed) knot ↔ removed≤length-knot)) := by
  refine ⟨by decide, ?_⟩
  unfold enough at *
  grind

end Talmud.RemnantKnotLength
