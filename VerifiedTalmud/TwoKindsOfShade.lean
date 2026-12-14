import VerifiedTalmud.Catalog

namespace Talmud.TwoKindsOfShade
open Catalog

/- SOURCE: Niddah 20b:23.
MODELING: Test whether a sunlit position with the object in hand shade can meet the intervening-light description. Assume hand shade implies local shade and no converse. -/

def specific (p : Person) (sun : Prop) (hand : Prop) := p=«rav-nachman-b-yaakov» ∧ sun ∧ hand

def mixed (sun : Prop) (shade : Prop) := sun ∧ shade

theorem compatibility (sun : Prop) (shade : Prop) (hand : Prop) : (hand → shade) → specific «rav-nachman-b-yaakov» sun hand → mixed sun shade := by
  unfold specific mixed at *
  grind

theorem limit (sun : Prop) (shade : Prop) (hand : Prop) : mixed sun shade ∧ ¬specific «rav-nachman-b-yaakov» sun hand ↔ sun ∧ shade ∧ ¬hand := by
  unfold specific mixed at *
  grind

end Talmud.TwoKindsOfShade
