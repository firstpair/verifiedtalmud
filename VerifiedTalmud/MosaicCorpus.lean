import VerifiedTalmud.Catalog

namespace Talmud.MosaicCorpus
open Catalog
set_option autoImplicit false

def account (speaker modelTeacher : Person) (total retained learnedAsBefore : Nat) :=
  speaker = «shmuel-(amora)» ∧ modelTeacher = «moses» ∧
  total = retained + 3000 ∧ learnedAsBefore = retained

theorem deficit (n r l : Nat) (h : account «shmuel-(amora)» «moses» n r l) :
    l < n ∧ n-l = 3000 := by
  unfold account at h
  omega

theorem coexistence (n : Nat) :
    (∃ r l, account «shmuel-(amora)» «moses» n r l ∧ 0 < l) ↔ 3000 < n := by
  simp only [account,true_and]
  constructor
  · rintro ⟨a,b,h,g⟩
    omega
  · intro h
    exact ⟨n-3000,n-3000,⟨by omega,rfl⟩,by omega⟩

end Talmud.MosaicCorpus
