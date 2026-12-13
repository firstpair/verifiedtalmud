import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 14a:15-16. Rabbi Eliezer’s protective inference faces a rival explanation in terms of sparing the scroll.
MODEL: Assume the practice calls for one of the two explanations and protection for transgressors implies protection for the obedient. Test whether the latter follows without excluding the scroll rationale. The answer starts beyond the citation.
-/
namespace Talmud.ProtectionOrScroll
open Catalog

def test (v : Person) (p s o : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((p ∨ s) ∧ (p → o))

theorem criterion (p s : Prop) :
    test «rabbi-eliezer-b-hyrcanus» p s False ↔ s ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (p s o : Prop) (h : test «rabbi-eliezer-b-hyrcanus» p s o) :
    (¬s → p ∧ o) ∧ (test «rabbi-eliezer-b-hyrcanus» p False o ↔ p) := by
  simp [test] at * <;> grind

end Talmud.ProtectionOrScroll
