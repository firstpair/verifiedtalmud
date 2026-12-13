import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 80a:9. Rabbi Elazar distinguishes immediate discovery from a later appearance of the document with the first husband.
MODEL: Take a positive immediacy window of unspecified duration, with an exclusive endpoint. Test resistance to this objection only.
-/
namespace Talmud.RecoveredDivorceRecord
open Catalog

def test (v : Person) (delivery window discovery : Nat) := v=«rabbi-elazar-b-shamua» ∧ delivery+window≤discovery

theorem criterion (d w t n : Nat) (h : test «rabbi-elazar-b-shamua» d w t) :
    ¬test «rabbi-elazar-b-shamua» (d+n) w t ↔ t-(d+w)<n := by
  simp [test] at * <;> grind

theorem boundary (d w t n : Nat) :
    test «rabbi-elazar-b-shamua» d (w+n) (t+n) ↔ test «rabbi-elazar-b-shamua» d w t := by
  simp [test] at * <;> grind

end Talmud.RecoveredDivorceRecord
