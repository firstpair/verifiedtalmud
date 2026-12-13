import VerifiedTalmud.Catalog
/-! Jerusalem Gittin 9:1:1–2. Compare a verbal exception for one
man with permission for just one, assuming a finite nonempty pool of
otherwise eligible persons. Treat a written exception separately. -/
namespace Talmud.ExceptOne
open Catalog

def broad (p : Person) (n k : Nat) := p = «rabbi-eliezer-b-hyrcanus» ∧ 0 < k ∧ k ≤ n
def oneExcluded (n k : Nat) := k+1=n ∧ 0 < k
theorem included (n k : Nat) (h : oneExcluded n k) : broad «rabbi-eliezer-b-hyrcanus» n k := by
  unfold oneExcluded at h
  exact ⟨rfl,by omega⟩
theorem newCase (n : Nat) :
    broad «rabbi-eliezer-b-hyrcanus» n 1 ∧ ¬oneExcluded n 1 ↔ n=1 ∨ 2<n := by
  simp [broad,oneExcluded]
  omega
theorem proper (n : Nat) (h : 2 ≤ n) :
    (∃ k, k < n ∧ broad «rabbi-eliezer-b-hyrcanus» n k ∧ ¬oneExcluded n k) ↔ 3 ≤ n := by
  simp only [broad,oneExcluded]
  constructor
  · rintro ⟨k,hk,a,b⟩
    omega
  · intro a
    exact ⟨1,by omega,⟨trivial,by omega⟩,by omega⟩
theorem overlap (n : Nat) : broad «rabbi-eliezer-b-hyrcanus» n 1 ∧ oneExcluded n 1 ↔ n=2 := by
  simp [broad,oneExcluded]
  omega

end Talmud.ExceptOne
