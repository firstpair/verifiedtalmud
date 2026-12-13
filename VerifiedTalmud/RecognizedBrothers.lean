import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 2:5:1. The mishna imposes a bond through a brother while excluding two birth categories.
MODEL: Use disjoint excluded counts, assuming other conditions for the bond.
-/
namespace Talmud.RecognizedBrothers
open Catalog

def bond (allBrothers first second : Nat) := first+second<allBrothers

theorem criterion (a f s : Nat) :
    (bond a f 0 ∧ ¬bond a f s) ↔ f<a ∧ a≤f+s := by
  simp [bond] at * <;> grind

theorem boundary (a f s k : Nat) :
    bond (a+k) (f+k) s ↔ bond a f s := by
  simp [bond] at * <;> grind

end Talmud.RecognizedBrothers
