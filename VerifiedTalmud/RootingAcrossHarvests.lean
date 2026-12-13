import VerifiedTalmud.Catalog

namespace Talmud.RootingAcrossHarvests
open Catalog

/- SOURCE: Menachot 68b:24–25.
MODELING: Compare the two grain windows offered in the hypothetical out-of-order argument. Treat before and after as strict, without assuming the argument succeeds. -/

def first (oldOmer : Nat) (oldLoaves : Nat) (rootO : Nat) := oldOmer<rootO ∧ rootO<oldLoaves

def second (oldLoaves : Nat) (newOmer : Nat) (rootL : Nat) := oldLoaves<rootL ∧ rootL<newOmer

theorem distinctCrops (oldOmer : Nat) (oldLoaves : Nat) (newOmer : Nat) (rootO : Nat) (rootL : Nat) : first oldOmer oldLoaves rootO → second oldLoaves newOmer rootL → rootO+2≤rootL := by
  unfold first second at *
  grind

theorem requiredSpan (oldOmer : Nat) (oldLoaves : Nat) (newOmer : Nat) (rootO : Nat) (rootL : Nat) : first oldOmer oldLoaves rootO → second oldLoaves newOmer rootL → oldOmer+4≤newOmer ∧ (oldOmer+4=newOmer → oldLoaves=oldOmer+2) := by
  unfold first second at *
  grind

end Talmud.RootingAcrossHarvests
