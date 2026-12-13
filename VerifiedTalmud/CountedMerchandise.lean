import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 72a:3-4. The Gemara distinguishes items normally counted from those exclusively counted in testing significance against a majority.
MODEL: Use recorded unit and bulk sales, with a positive unit count witnessing the broad practice. This tests only the proposed significance criteria.
-/
namespace Talmud.CountedMerchandise
open Catalog

def significant (strict : Prop) (unit bulk : Nat) := unit>0 ∧ (strict → bulk=0)

theorem criterion (u b : Nat) :
    significant False u b ∧ ¬significant True u b ↔ u>0 ∧ b>0 := by
  simp [significant] at * <;> grind

theorem boundary (u b k : Nat) (h : significant True u b) :
    significant False u (b+k) ∧ (¬significant True u (b+k) ↔ k>0) := by
  simp [significant] at * <;> grind

end Talmud.CountedMerchandise
