import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 50a:15. Rabbah Tosefa’a distinguishes joining a group of three from receiving retrospective credit after individual grace.
MODEL: Assume three participants and exactly one earlier completion. Individual eligibility requires the invitation before that diner’s completion.
-/
namespace Talmud.NonretroactiveZimmun
open Catalog

def test (v : Person) (invite finish : Nat) := v=«rabbah-tosafaah» ∧ invite<finish

theorem criterion (i a b c : Nat) :
    ¬test «rabbah-tosafaah» i a ∧ test «rabbah-tosafaah» i b ∧ test «rabbah-tosafaah» i c ↔ a≤i ∧ i<min b c := by
  simp [test] at * <;> grind

theorem boundary (a b c : Nat) :
    (∃ i, ¬test «rabbah-tosafaah» i a ∧ test «rabbah-tosafaah» i b ∧ test «rabbah-tosafaah» i c) ↔ a<min b c := by
  constructor
  · rintro ⟨i,h⟩
    simp [test] at h <;> omega
  · intro k
    exact ⟨a,by simp [test] <;> omega⟩

end Talmud.NonretroactiveZimmun
