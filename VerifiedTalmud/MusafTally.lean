import VerifiedTalmud.Catalog

namespace Talmud.MusafTally
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:1:4.
MODELING: Tanhuma’s reply supplies a musaf occurrence alongside those in the chapter. Test the additive tally without assuming every practice has a distinct verse. -/

def matchCount (p : Person) (chapter : Nat) (additional : Nat) (kinds : Nat) := p=«rabbi-tanhuma-b-abba» ∧ chapter+additional=kinds

theorem uniqueSupplement (additional : Nat) : matchCount «rabbi-tanhuma-b-abba» 5 additional 6 ↔ additional=1 := by
  unfold matchCount at *
  grind

theorem doubleCounting (chapter : Nat) (kinds : Nat) : matchCount «rabbi-tanhuma-b-abba» chapter 1 kinds → chapter≠kinds := by
  unfold matchCount at *
  grind

end Talmud.MusafTally
