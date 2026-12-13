import VerifiedTalmud.Catalog

namespace Talmud.ForgivenBondTiming
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 1:5:7.
MODELING: Do not assign the two views individually to Hanania and Mana. Take the bond's delivery as no earlier than forgiveness and both acts as effective once reached. -/

def early (forgive : Nat) (now : Nat) := forgive≤now

def late (forgive : Nat) (deliver : Nat) (now : Nat) := forgive≤now ∧ deliver≤now

theorem outstandingInterval (forgive : Nat) (deliver : Nat) (now : Nat) : early forgive now ∧ ¬late forgive deliver now ↔ forgive≤now ∧ now<deliver := by
  unfold early late at *
  grind

theorem delaySensitivity (forgive : Nat) (deliver : Nat) : forgive<deliver → early forgive (deliver-1) ∧ ¬late forgive deliver (deliver-1) ∧ early forgive deliver ∧ late forgive deliver deliver := by
  unfold early late at *
  grind

end Talmud.ForgivenBondTiming
