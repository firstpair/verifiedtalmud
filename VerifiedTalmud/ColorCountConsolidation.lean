import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 2:6:3. The discussion of Rabbi Meir’s classification answers the apparent seven by assimilating two added descriptions to earth water.
MODEL: Follow the explicit similarity answer without identifying עקיבה from the conflicting translation. Let n be the prior count, s the number of two additions subsumed, and x the resulting distinct count. Assume no other overlaps.
-/
namespace Talmud.ColorCountConsolidation
open Catalog

def test (v : Person) (n s x : Nat) := v=«rabbi-meir» ∧ (n+2=7 ∧ s≤2 ∧ x+s=7)

theorem criterion (n s x : Nat) (q : test «rabbi-meir» n s x) :
    n≤x ∧ x≤7 ∧ (x=n ↔ s=2) := by
  simp [test] at * <;> grind

theorem boundary (n s x u y : Nat) (q : test «rabbi-meir» n s x) (k : test «rabbi-meir» n u y) :
    (x<y ↔ u<s) ∧ (u≤s → y-x=s-u) := by
  simp [test] at * <;> grind

end Talmud.ColorCountConsolidation
