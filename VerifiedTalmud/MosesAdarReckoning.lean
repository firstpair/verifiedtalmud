import VerifiedTalmud.Catalog
/-! 38a:5–7. MODELING use thirty days in the intervening Adar and the backward reckoning given by the baraita. Calendar indices start at day one. -/
namespace Talmud.MosesAdarReckoning
open Catalog

def countBack (subject : Person) (length crossing death mourning preparation : Nat) :=
  subject = «moses» ∧ 1 ≤ death ∧ death ≤ length ∧
  death + mourning + preparation = length + crossing

theorem solve (m p l c d : Nat) (h : countBack «moses» l c d m p) : d = l + c - (m + p) := by
  unfold countBack at h
  omega

theorem admissible (m p l c : Nat) :
    (∃ d, countBack «moses» l c d m p) ↔ c ≤ m+p ∧ m+p < l+c := by
  simp [countBack]
  constructor
  · rintro ⟨d,h,k,r⟩
    omega
  · intro h
    exact ⟨l+c-(m+p),by omega,by omega,by omega⟩

theorem date (d : Nat) : countBack «moses» 30 10 d 30 3 ↔ d = 7 := by
  simp [countBack]
  omega

theorem lengthSensitive (d : Nat) : countBack «moses» 29 10 d 30 3 ↔ d = 6 := by
  simp [countBack]
  omega

end Talmud.MosesAdarReckoning
