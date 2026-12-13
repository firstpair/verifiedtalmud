import VerifiedTalmud.Catalog

namespace Talmud.ArtificialEighthSea
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 12:3:16.
MODELING: Restrict the list to the seven named waters and the objection from Homs. Treat the imperial creation of a lake as the proposed reason to exclude one artificial addition. No geographic identification is needed. -/

def counted (p : Person) (oldCount : Nat) (proposed : Nat) (artificial : Nat) (extra : Nat) := p=«diocletian» ∧ oldCount=7 ∧ proposed=oldCount+extra ∧ artificial≤extra

theorem reconciliationCriterion (oldCount : Nat) (proposed : Nat) (artificial : Nat) (extra : Nat) : counted «diocletian» oldCount proposed artificial extra → (proposed-artificial=7 ↔ artificial=extra) := by
  unfold counted at *
  grind

theorem oneLakeCannotCoverTwoObjections (oldCount : Nat) (proposed : Nat) (artificial : Nat) (extra : Nat) : counted «diocletian» oldCount proposed artificial extra → artificial=1 → (7<proposed-artificial ↔ 2≤extra) := by
  unfold counted at *
  grind

end Talmud.ArtificialEighthSea
