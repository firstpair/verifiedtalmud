import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 20b:7-8. Ifera Hurmiz’s second test of Rava distinguishes attribution of the last answer from the outward appearance of success.
MODEL: Read the final sample as one of the sixty. Contrast fifty-nine identifications plus the coincidental sign with an assumption of direct identification in every case. This models the narrative only.
-/
namespace Talmud.LastSampleDistinction
open Catalog

def test (v w : Person) (d s a : Nat) := v=«rava» ∧ w=«ifera-hurmiz» ∧ (d+1=60 ∧ s≤1 ∧ a=d+s)

theorem criterion (d s a : Nat) (h : test «rava» «ifera-hurmiz» d s a) :
    a=59 ∨ a=60 ∧ s=1 := by
  simp [test,«rava»,«ifera-hurmiz»] at * <;> grind

theorem boundary (d s a : Nat) (h : test «rava» «ifera-hurmiz» d s a) (q : a=60) :
    d<a ∧ ¬test «rava» «ifera-hurmiz» a 0 a := by
  simp [test,«rava»,«ifera-hurmiz»] at * <;> grind

end Talmud.LastSampleDistinction
