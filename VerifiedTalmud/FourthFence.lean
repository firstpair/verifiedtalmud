import VerifiedTalmud.Catalog

namespace Talmud.FourthFence
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 1:3:1.
MODELING: Use the English reading that the enclosed party completes the fourth side. Let each of the first three amounts denote the portion that could be charged on that side. No choice of valuation or allocation rule is implicit. -/

def earlier (p : Person) (fourth : Bool) (a b c : Nat) :=
  if p = «rabbi-yose-b-chalafta» ∧ fourth = true then a+b+c else 0

theorem change (a b c : Nat) :
    earlier «rabbi-yose-b-chalafta» false a b c <
      earlier «rabbi-yose-b-chalafta» true a b c ↔ a > 0 ∨ b > 0 ∨ c > 0 := by
  simp [earlier]
  <;> omega

theorem addSideCost (f : Bool) (a b c k : Nat) (pos : 0 < k) :
    earlier «rabbi-yose-b-chalafta» f a b (c+k) =
      earlier «rabbi-yose-b-chalafta» f a b c + k ↔ f = true := by
  cases f <;> simp [earlier] <;> omega

theorem ambiguous (n : Nat) (pos : 0 < n) :
    ∃ a b c x y z : Nat, a ≠ x ∧ earlier «rabbi-yose-b-chalafta» true a b c = n ∧
      earlier «rabbi-yose-b-chalafta» true x y z = n := by
  exact ⟨n,0,0,0,n,0,by simp [earlier]; omega⟩

end Talmud.FourthFence
