import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 1:4:7. Rabbi Yose’s three intervals accrue across pregnancy and nursing.
MODEL: Assume consecutive qualifying intervals and integral counts, leaving the physiological question open.
-/
namespace Talmud.PregnancyNursingCarry
open Catalog

def test (v : Person) (p n : Nat) := v=«rabbi-yose-b-chalafta» ∧ (3≤p+n)

theorem criterion (p n : Nat) :
    test «rabbi-yose-b-chalafta» p n ∧ ¬test «rabbi-yose-b-chalafta» 0 n ∧ ¬test «rabbi-yose-b-chalafta» p 0 ↔ p≤2 ∧ n≤2 ∧ 3≤p+n := by
  simp [test] at * <;> grind

theorem boundary (p n : Nat) (h : p≤3) :
    test «rabbi-yose-b-chalafta» p n ∧ (∀ k, test «rabbi-yose-b-chalafta» p k → n≤k) ↔ n=3-p := by
  constructor
  · rintro ⟨a,b⟩
    have c := b (3-p) (by simp [test] <;> omega)
    simp [test] at a
    omega
  · intro e
    simp [test] at * <;> grind

end Talmud.PregnancyNursingCarry
