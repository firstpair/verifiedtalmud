import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 52b:12-15. Rabbi Hanina ben Antigonus distinguishes two patterns that raise concern despite the ordinary stain rule.
MODEL: Count distinct inspected stained robes r and direct days d in the two examples. Test only those patterns, not all possible cases or permission to consume an offering.
-/
namespace Talmud.SeparateRobeEvidence
open Catalog

def test (v : Person) (r d : Nat) := v=«rabbi-hanina-b-antigonos» ∧ ((r=3 ∧ d=0) ∨ (r=1 ∧ d=2))

theorem criterion (r d : Nat) (h : test «rabbi-hanina-b-antigonos» r d) :
    r+d=3 ∧ 0<r ∧ d<3 := by
  simp [test] at * <;> omega

theorem boundary (r d : Nat) (h : r+d=3) :
    (test «rabbi-hanina-b-antigonos» r d ↔ d=0 ∨ d=2) ∧ (d=1 → ¬test «rabbi-hanina-b-antigonos» r d) := by
  simp [test] at * <;> omega

end Talmud.SeparateRobeEvidence
