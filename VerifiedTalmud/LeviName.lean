import VerifiedTalmud.Catalog

namespace Talmud.LeviName
open Catalog

/- SOURCE: Bava Batra 109b:7.
MODELING: The reply allows a personal name to explain Micah’s auspicious reading. Do not identify this Levi with any named biblical ancestor. -/

def possible (named : Prop) (sign : Prop) := named → sign

def inference (tribe : Prop) (sign : Prop) := sign → tribe

theorem alternativeExplanation (named : Prop) (tribe : Prop) (sign : Prop) : possible named sign → named → ¬tribe → sign ∧ ¬inference tribe sign := by
  unfold possible inference at *
  grind

theorem ancestryBridge (named : Prop) (tribe : Prop) (sign : Prop) : named → possible named sign → (inference tribe sign ↔ (named → tribe)) := by
  unfold possible inference at *
  grind

end Talmud.LeviName
