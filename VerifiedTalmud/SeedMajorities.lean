import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 93b:1-2. Rabbi Yose and his interlocutors are distinguished by volume for planting versus buyer count.
MODEL: Normalize to one planting customer buying a bulk amount and several other customers buying one unit each.
-/
namespace Talmud.SeedMajorities
open Catalog

def test (v : Person) (bulk others : Nat) := v=«rabbi-yose-b-chalafta» ∧ others<bulk

theorem separate (a b : Nat) :
    (test «rabbi-yose-b-chalafta» a b ∧ 1<b) ↔ 2≤b ∧ b+1≤a := by
  simp [test] at * <;> omega

theorem minimum (a : Nat) :
    (∃ b, test «rabbi-yose-b-chalafta» a b ∧ 1<b) ↔ 3≤a := by
  constructor
  · rintro ⟨b,h,k⟩; simp [test] at h; omega
  · intro h; exact ⟨2,by simp [test]; omega,by decide⟩

end Talmud.SeedMajorities
