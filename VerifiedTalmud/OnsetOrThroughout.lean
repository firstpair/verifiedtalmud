import VerifiedTalmud.Catalog

namespace Talmud.OnsetOrThroughout
open Catalog

/- SOURCE: Keritot 18b:10–11.
MODELING: Take zero as the beginning and length as the first tick outside the day. Test Abaye’s suggestion of an opening instant only against the reply on doubt arising during the day. No inference on separate charges. -/

def opening (p : Person) (moment : Nat) := p=abaye ∧ moment=0

def whole (p : Person) (moment : Nat) (length : Nat) := p=«rabbah-bar-bar-chanah» ∧ moment<length

theorem lateCounterexample (length : Nat) : 1<length → whole «rabbah-bar-bar-chanah» (length-1) length ∧ ¬opening abaye (length-1) := by
  unfold opening whole at *
  grind

theorem initialSegment (moment : Nat) (length : Nat) : opening abaye moment → whole «rabbah-bar-bar-chanah» moment length → ∀ n : Nat, moment<n → n<length → whole «rabbah-bar-bar-chanah» n length ∧ ¬opening abaye n := by
  unfold opening whole at *
  grind

end Talmud.OnsetOrThroughout
