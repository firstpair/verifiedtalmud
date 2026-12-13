import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:6:3. Rabbi Yose ben Bun’s apparent conflict is answered by a projection beyond three without width four.
MODEL: Use integral handbreadths and strict beyond. Test the proposed resolution only.
-/
namespace Talmud.ProjectionGapReply
open Catalog

def test (v : Person) (g w : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ (3<g ∧ w<4)

theorem criterion (g w k : Nat) (h : test «rebbi-yose-b-rebbu-abun» g w) :
    test «rebbi-yose-b-rebbu-abun» (g-k) (w+k) ↔ k<g-3 ∧ k<4-w := by
  simp [test] at * <;> grind

theorem boundary (g w : Nat) :
    test «rebbi-yose-b-rebbu-abun» g w ∧ ¬test «rebbi-yose-b-rebbu-abun» (g-1) w ∧ ¬test «rebbi-yose-b-rebbu-abun» g (w+1) ↔ g=4 ∧ w=3 := by
  simp [test] at * <;> grind

end Talmud.ProjectionGapReply
