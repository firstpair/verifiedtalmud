import VerifiedTalmud.Catalog
/-! 3:3:3. Ordered stages in the journey, writing and erasure. Model consecration as persistent through these stages. -/
namespace Talmud.OnTheRoad
open Catalog

def latest (p : Person) := if p = «rabbi-chiyya» then 0 else 1
def within (p : Person) (start : Nat) := start ≤ latest p
theorem earlier (s : Nat) (h : within «rabbi-chiyya» s) : s = 0 ∧ s < 2 := by
  simp [within,latest] at h; omega
theorem gap : ∃ s, s < 2 ∧ ¬ within «rabbi-chiyya» s := by
  exact ⟨1,by decide,by simp [within,latest]⟩

end Talmud.OnTheRoad
