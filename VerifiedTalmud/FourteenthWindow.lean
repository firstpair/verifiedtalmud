import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FourteenthWindow
open Catalog

/- SOURCE: Zevachim 11b:18.
MODELING: Oshaya’s report that the entire daytime qualifies for timing on the fourteenth. Compare a noon opening, other conditions fixed. -/

def whole (p : Person) (dawn : Nat) (dusk : Nat) (moment : Nat) := p=«rabbi-oshaya» ∧ dawn≤moment ∧ moment<dusk

def late (noon : Nat) (dusk : Nat) (moment : Nat) := noon≤moment ∧ moment<dusk

def attribution18 : List String := ["גמ׳", "אמר", "רבי", "אלעזר", "אמר", "רבי", "אושעיא", "מכשיר", "היה", "בן", "בתירא", "בפסח", "ששחטו", "שחרית", "בארבעה", "עשר", "לשמו", "דכוליה", "יומא", "זימניה", "הוא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution18.drop 2).take 2 = ["רבי", "אלעזר"]) else
  if p = «ben-beteira-paschal-offering» then decide ((attribution18.drop 9).take 2 = ["בן", "בתירא"]) else
  false

theorem addedInterval (dawn : Nat) (noon : Nat) (dusk : Nat) (moment : Nat) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «ben-beteira-paschal-offering» = true) ∧
    (dawn<noon → noon<dusk → (whole «rabbi-oshaya» dawn dusk moment ∧ ¬late noon dusk moment ↔ dawn≤moment ∧ moment<noon)) := by
  refine ⟨by decide, ?_⟩
  unfold whole late at *
  grind

theorem agreementAfterNoon (dawn : Nat) (noon : Nat) (dusk : Nat) (moment : Nat) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «ben-beteira-paschal-offering» = true) ∧
    (dawn≤noon → noon≤moment → (whole «rabbi-oshaya» dawn dusk moment ↔ late noon dusk moment)) := by
  refine ⟨by decide, ?_⟩
  unfold whole late at *
  grind

end Talmud.FourteenthWindow
