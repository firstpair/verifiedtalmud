import VerifiedTalmud.Catalog

namespace Talmud.RitualPairs
open Catalog

/- SOURCE: Menachot 61a:9–10.
MODELING: Encode Simeon’s three rows in order, with indicators for laying hands and the two distinct waving requirements. Follow the bracketed negative for communal offerings. -/

def row (p : Person) (hands early late : Nat) :=
 p=«shimon-bar-yochai» ∧ ((hands=1 ∧ early=0 ∧ late=1) ∨
 (hands=0 ∧ early=1 ∧ late=1) ∨ (hands=1 ∧ early=1 ∧ late=0))

theorem count (h e l : Nat) (k : row «shimon-bar-yochai» h e l) : h+e+l=2 := by
  unfold row at *
  grind

theorem recover (h e l a : Nat) (k : row «shimon-bar-yochai» h e l) (j : row «shimon-bar-yochai» a e l) : a=h := by
  unfold row at *
  grind

end Talmud.RitualPairs
