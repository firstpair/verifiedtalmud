import VerifiedTalmud.Catalog
/-! 44a:12–13. Huna assigns David’s two reported actions to opposite sides of Ittai’s arrival. Times are ordered stage indices. -/
namespace Talmud.IttaiBoundary
open Catalog

def account (reader king : Person) (burn arrival carry : Nat) : Prop :=
  reader = «rav-huna» ∧ king = «king-david» ∧ burn < arrival ∧ arrival < carry
theorem separated (b a c : Nat) (h : account «rav-huna» «king-david» b a c) :
    b + 2 ≤ c ∧ ¬ account «rav-huna» «king-david» c a b := by simp [account] at *; omega
theorem interpolate (b c : Nat) : (∃ a, account «rav-huna» «king-david» b a c) ↔ b+2 ≤ c := by
  simp [account]; constructor
  · rintro ⟨a,h,k⟩; omega
  · intro h; exact ⟨b+1,by omega,by omega⟩
theorem tight (b a : Nat) (h : account «rav-huna» «king-david» b a (b+2)) : a = b+1 := by
  simp [account] at h; omega

end Talmud.IttaiBoundary
