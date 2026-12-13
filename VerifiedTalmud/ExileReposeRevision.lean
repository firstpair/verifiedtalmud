import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 24a:29. Jeremiah’s promise of repose revises Moses’ denial of repose in exile.
MODEL: Test the same exile interval and a proposed restriction of the denial to an initial segment. The temporal restriction is a consistency test, not the Gemara’s explanation.
-/
namespace Talmud.ExileReposeRevision
open Catalog

def test (v : Person) (r d e : Nat) := r<e ∧ (v=«moses» ∧ d≤r ∨ v=«jeremiah»)

theorem criterion (r d e : Nat) (q : test «jeremiah» r d e) :
    ¬test «moses» r e e ∧ (test «moses» r d e ↔ d≤r) := by
  simp [test,«moses»,«jeremiah»] at * <;> grind

theorem boundary (d e : Nat) :
    (∃ r : Nat, test «moses» r d e ∧ test «jeremiah» r d e) ↔ d<e := by
  constructor
  · rintro ⟨r,h,_⟩
    simp [test, «moses», «jeremiah»] at h
    omega
  · intro h
    exact ⟨d, by simp [test,h], by simp [test,h]⟩

end Talmud.ExileReposeRevision
