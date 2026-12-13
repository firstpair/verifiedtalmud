import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 76a:9-10. Rav Yosef’s reconstructed reply contrasts waste under strong squeezing with residual mixture under weak squeezing.
MODEL: Model intensity by integers with a minimum for separation and maximum avoiding loss. The order of thresholds is an explicit hypothesis.
-/
namespace Talmud.SqueezingDilemma
open Catalog

def test (v : Person) (needed safe intensity : Nat) := v=«rav-yosef-b-chiyya» ∧ needed≤intensity ∧ intensity≤safe

theorem criterion (n s : Nat) :
    (∃ i, test «rav-yosef-b-chiyya» n s i) ↔ n≤s := by
  constructor
  · rintro ⟨i,_,x,y⟩
    omega
  · intro h
    exact ⟨n,rfl,by omega⟩

theorem boundary (n s i : Nat) (h : test «rav-yosef-b-chiyya» n s i) :
    (∀ j, test «rav-yosef-b-chiyya» n s j → j=i) ↔ n=s := by
  constructor
  · intro k
    obtain ⟨_,x,y⟩ := h
    exact (k n ⟨rfl,by omega⟩).trans (k s ⟨rfl,by omega⟩).symm
  · intro p j q
    simp [test] at * <;> omega

end Talmud.SqueezingDilemma
