import VerifiedTalmud.Catalog

namespace Talmud.ShoulderRest
open Catalog

/- SOURCE: Eruvin 9a:8–9.
MODELING: Use square sides in handbreadths. Compare Rava’s proposed application with Abaye’s added height distinction for this example. -/

def wideUse (p : Person) (width : Nat) (exchange : Prop) := p=rava ∧ width<4 ∧ ¬exchange

def restricted (p : Person) (width : Nat) (height : Nat) (exchange : Prop) := p=abaye ∧ width<4 ∧ height≥3 ∧ ¬exchange

theorem lostRange (width : Nat) (height : Nat) (exchange : Prop) : wideUse rava width exchange ∧ ¬restricted abaye width height exchange ↔ width<4 ∧ height<3 ∧ ¬exchange := by
  unfold wideUse restricted at *
  grind

theorem unitAdjustment (width : Nat) (height : Nat) (exchange : Prop) : wideUse rava width exchange → (¬restricted abaye width height exchange ∧ restricted abaye width (height+1) exchange ↔ height=2) := by
  unfold wideUse restricted at *
  grind

end Talmud.ShoulderRest
