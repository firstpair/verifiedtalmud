import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 36a:13-14. The objection challenges an account of Rabbi Akiva’s full month by plowing alone.
MODEL: Compare a completed act with a full month of possession. Use arbitrary common time units and assume completion by elapsed time t.
-/
namespace Talmud.PlowingDurationObjection
open Catalog

def test (v : Person) (m t p : Nat) := v=«rabbi-akiva» ∧ (p≤t ∧ t<m)

theorem criterion (m p : Nat) :
    (∃ t : Nat, test «rabbi-akiva» m t p) ↔ p<m := by
  constructor
  · rintro ⟨t,h⟩
    grind [test]
  · intro h
    exact ⟨p,by grind [test]⟩

theorem boundary (m t p k : Nat) (h : test «rabbi-akiva» m t p) :
    test «rabbi-akiva» m (t+k) p ↔ k<m-t := by
  simp [test] at * <;> grind

end Talmud.PlowingDurationObjection
