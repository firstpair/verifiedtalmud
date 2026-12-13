import VerifiedTalmud.Catalog
/-! 5:7:2. SOURCE Yannai on joint placement of the last stone. MODELING an abstract threshold event counted once even with two participants. -/
namespace Talmud.JointPitCompletion
open Catalog

def crossing (p : Person) (prior increment : Nat) :=
  p = «rabbi-yannai» ∧ prior < 10 ∧ prior + increment = 10

theorem finalPart (a k : Nat) : crossing «rabbi-yannai» a k ↔ a < 10 ∧ k = 10-a := by
  simp [crossing]
  omega

theorem doubleCount (a k : Nat) (h : crossing «rabbi-yannai» a k) : 10 < a+k+k := by
  simp [crossing] at h
  omega

theorem sequential (a k j : Nat) (h : crossing «rabbi-yannai» a k) : ¬ crossing «rabbi-yannai» (a+k) j := by
  simp [crossing] at h ⊢
  omega

end Talmud.JointPitCompletion
