import VerifiedTalmud.Catalog

namespace Talmud.CheckingPurposes
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 2:1:2.
MODELING: Use the final distinction between types of checking. Model comparative praise only for discharge checks under the stated restriction. -/

def praise (first : Nat) (second : Nat) (discharge : Prop) (semen : Prop) := discharge ∧ ¬semen ∧ second<first

theorem asymmetry (first : Nat) (second : Nat) (discharge : Prop) (semen : Prop) : praise first second discharge semen → ¬praise second first discharge semen := by
  unfold praise at *
  grind

theorem noPreference (first : Nat) (second : Nat) (discharge : Prop) (semen : Prop) : discharge → ¬semen → (¬praise first second discharge semen ∧ ¬praise second first discharge semen ↔ first=second) := by
  unfold praise at *
  grind

end Talmud.CheckingPurposes
