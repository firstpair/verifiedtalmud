import VerifiedTalmud.Catalog

namespace Talmud.SpecificBequest
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:3:6.
MODELING: In the inheritance analogy compare a specific bequest plus participation in the remainder to an exclusive bequest. Do not assign the two explanations individually to Huna or colleagues. -/

def inclusive (special : Nat) (share : Nat) (total : Nat) := total=special+share

def exclusive (special : Nat) (total : Nat) := total=special

theorem whatSeparatesTheReadings (special : Nat) (share : Nat) (total : Nat) : inclusive special share total → (exclusive special total ↔ share=0) := by
  unfold inclusive exclusive at *
  grind

theorem recoverableRemainder (special : Nat) (share : Nat) (total : Nat) : inclusive special share total → total-special=share ∧ (special<total ↔ 0<share) := by
  unfold inclusive at *
  grind

end Talmud.SpecificBequest
