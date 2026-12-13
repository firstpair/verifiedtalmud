import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 31b:7-8. The response to the objection addressed to Rav Ashi distinguishes two mixed practices by which medium predominates.
MODEL: Represent monetary and documentary counts separately. The response, not independently attributed in the Hebrew, uses the majority of deeds to explain the date requirement. Exclude ties.
-/
namespace Talmud.BetrothalDocumentMajority
open Catalog

def test (v : Person) (m d : Nat) := v=«rav-ashi» ∧ (0<m ∧ m<d)

theorem criterion (m d k : Nat) (h : test «rav-ashi» m d) (q : k≤d) :
    test «rav-ashi» (m+k) (d-k) ↔ 2*k<d-m := by
  simp [test] at * <;> grind

theorem boundary (m d a b : Nat) (h : test «rav-ashi» m d) (q : test «rav-ashi» b a) :
    test «rav-ashi» (m+a) (d+b) ↔ a-b<d-m := by
  simp [test] at * <;> grind

end Talmud.BetrothalDocumentMajority
