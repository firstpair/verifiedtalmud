import VerifiedTalmud.Catalog

namespace Talmud.TwoHandsAndPriorBond
open Catalog

/- SOURCE: Kiddushin 44a:6–8.
MODELING: Test the answer distinguishing maamar through the bond already in place from Yehuda's rule for ordinary acquisition. This is a suggested attribution rather than a final one. -/

def regular (p : Person) (ordinary : Prop) (dual : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (ordinary → ¬dual)

def qualification (bond : Prop) (dual : Prop) := dual → bond

theorem aDistinguishingCounterexample (bond : Prop) (ordinary : Prop) (dual : Prop) : regular «rabbi-yehudah-b-ilai» ordinary dual → qualification bond dual → dual → bond ∧ ¬ordinary := by
  unfold regular qualification at *
  grind

theorem noPositiveMandate (bond : Prop) (ordinary : Prop) : bond → ¬ordinary → regular «rabbi-yehudah-b-ilai» ordinary True ∧ qualification bond True ∧ regular «rabbi-yehudah-b-ilai» ordinary False ∧ qualification bond False := by
  unfold regular qualification at *
  grind

end Talmud.TwoHandsAndPriorBond
