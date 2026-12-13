import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 60b:13. Rav Pappa reads Sihon’s acquisition as changing the applicability of the prohibition concerning Moab.
MODEL: Compare current holding with historical origin. Mark a completed intermediate transfer before time t by d<t and assume the original territory was Moabite. Only the specific obstacle is tested.
-/
namespace Talmud.HeshbonPriorTitle
open Catalog

def test (v w : Person) (d t : Nat) := v=«rav-pappa» ∧ w=«sichon1» ∧ (d<t)

theorem criterion (d t k : Nat) :
    test «rav-pappa» «sichon1» d (t+k) ∧ ¬test «rav-pappa» «sichon1» d t ↔ t≤d ∧ d-t<k := by
  simp [test,«rav-pappa»,«sichon1»] at * <;> grind

theorem boundary (d t k : Nat) (q : test «rav-pappa» «sichon1» d t) :
    test «rav-pappa» «sichon1» (d+k) t ↔ k<t-d := by
  simp [test,«rav-pappa»,«sichon1»] at * <;> grind

end Talmud.HeshbonPriorTitle
