import VerifiedTalmud.Catalog

namespace Talmud.OnePerPair
open Catalog

/- SOURCE: Yevamot 19a:12–13.
MODELING: Count exempt seconds in Rava's two distinct pairs. Amram's local rule supplies at most one exemption per pair, and the cited both supplies two in total. -/

def cap (p : Person) (firstPair : Nat) (otherPair : Nat) := p=«rav-amram» ∧ firstPair≤1 ∧ otherPair≤1

def account (p : Person) (firstPair : Nat) (otherPair : Nat) (total : Nat) := p=rava ∧ total=firstPair+otherPair

theorem reconstructingBoth (firstPair : Nat) (otherPair : Nat) (total : Nat) : cap «rav-amram» firstPair otherPair → account rava firstPair otherPair total → (total=2 ↔ firstPair=1 ∧ otherPair=1) := by
  unfold cap account at *
  grind

theorem onePairInsufficient (firstPair : Nat) (otherPair : Nat) (total : Nat) : cap «rav-amram» firstPair otherPair → account rava firstPair otherPair total → firstPair=0 ∨ otherPair=0 → total≤1 := by
  unfold cap account at *
  grind

end Talmud.OnePerPair
