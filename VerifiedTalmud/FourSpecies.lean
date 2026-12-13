import VerifiedTalmud.Catalog

namespace Talmud.FourSpecies
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:1:2.
MODELING: Ishmael son of Yose lists four kinds for the halter in his father's name. Count the kinds represented once each and group horse with mule and camel with donkey. -/

def fourSpecies (p : Person) (firstPair : Nat) (lastPair : Nat) (count : Nat) := p=«rabbi-yishmael-b-yose» ∧ (firstPair≤2 ∧ lastPair≤2 ∧ count=firstPair+lastPair)

theorem criterion (firstPair : Nat) (lastPair : Nat) (count : Nat) (h : fourSpecies «rabbi-yishmael-b-yose» firstPair lastPair count) : count=4 ↔ firstPair=2 ∧ lastPair=2 := by
  unfold fourSpecies at *
  grind

theorem consequence (firstPair : Nat) (lastPair : Nat) (count : Nat) (h : fourSpecies «rabbi-yishmael-b-yose» firstPair lastPair count) : count=3 ↔ (firstPair=1 ∧ lastPair=2) ∨ (firstPair=2 ∧ lastPair=1) := by
  unfold fourSpecies at *
  grind

end Talmud.FourSpecies
