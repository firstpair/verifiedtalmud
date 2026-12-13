import VerifiedTalmud.Catalog

namespace Talmud.RecoveryDayLimit
open Catalog

/- SOURCE: Yevamot 121a:4.
MODELING: Treat Rav Dimi of Nehardea's and Rava's affirmative decisions after three and five days as a test of a proposed common inclusive time ceiling only. Do not infer a general ruling from these incidents. -/

def first (p : Person) (shortWait : Nat) := p=«rav-dimi-of-nehardea» ∧ shortWait=3

def second (p : Person) (longWait : Nat) := p=rava ∧ longWait=5

def admits (shortWait : Nat) (longWait : Nat) (limit : Nat) := shortWait≤limit ∧ longWait≤limit

theorem necessaryCeiling (shortWait : Nat) (longWait : Nat) (limit : Nat) : first «rav-dimi-of-nehardea» shortWait → second rava longWait → (admits shortWait longWait limit ↔ 5≤limit) := by
  unfold first second admits at *
  grind

theorem discriminatingCeilings (shortWait : Nat) (longWait : Nat) (limit : Nat) : first «rav-dimi-of-nehardea» shortWait → second rava longWait → (shortWait≤limit ∧ ¬admits shortWait longWait limit ↔ limit=3 ∨ limit=4) := by
  unfold first second admits at *
  grind

end Talmud.RecoveryDayLimit
