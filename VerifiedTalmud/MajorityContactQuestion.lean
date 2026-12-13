import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 2:7:2. Samuel the brother of Hoshaia reports Jeremiah’s question whether majority is required also for touch.
MODEL: Compare positive touch with strict majority contact when the carrying route independently requires a majority. The question remains open.
-/
namespace Talmud.MajorityContactQuestion
open Catalog

def test (v : Person) (loaded touched total : Nat) (strict : Prop) := v=«rebbi-samuel-the-brother-of-rebbi-hoshaia» ∧ (total<2*loaded ∨ (strict ∧ total<2*touched) ∨ (¬strict ∧ 0<touched))

theorem criterion (l t n : Nat) :
    test «rebbi-samuel-the-brother-of-rebbi-hoshaia» l t n False ∧ ¬test «rebbi-samuel-the-brother-of-rebbi-hoshaia» l t n True ↔ 2*l≤n ∧ t>0 ∧ 2*t≤n := by
  simp [test] at * <;> grind

theorem boundary (l n : Nat) :
    (∃ t, test «rebbi-samuel-the-brother-of-rebbi-hoshaia» l t n False ∧ ¬test «rebbi-samuel-the-brother-of-rebbi-hoshaia» l t n True) ↔ 2*l≤n ∧ 2≤n := by
  constructor
  · rintro ⟨t,h⟩
    rw [criterion] at h
    omega
  · intro h
    exact ⟨1,(criterion l 1 n).2 (by omega)⟩

end Talmud.MajorityContactQuestion
