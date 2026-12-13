import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 59a:12. Rabbi Eliezer treats an oven cut into sections with sand between successive sections as pure.
MODEL: For a linear stack with n sections and s distinct sand-filled interfaces, identify exactly the complete separation premise. The model draws no converse about purity for incomplete stacks.
-/
namespace Talmud.SegmentedOvenSeparators
open Catalog

def test (v : Person) (n s : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (2≤n ∧ n=s+1)

theorem criterion (n s m t : Nat) (p : test «rabbi-eliezer-b-hyrcanus» n s) (q : test «rabbi-eliezer-b-hyrcanus» m t) :
    ¬test «rabbi-eliezer-b-hyrcanus» (n+m) (s+t) ∧ test «rabbi-eliezer-b-hyrcanus» (n+m) (s+t+1) := by
  simp [test] at * <;> grind

theorem boundary (n s k : Nat) (p : test «rabbi-eliezer-b-hyrcanus» n s) :
    test «rabbi-eliezer-b-hyrcanus» (n-k) (s-k) ↔ k<s := by
  simp [test] at * <;> omega

end Talmud.SegmentedOvenSeparators
