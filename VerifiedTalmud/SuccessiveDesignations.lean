import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 73b:3. Rabbi Yose distinguishes a double designation intended initially from a later change of mind.
MODEL: Assume the first declaration stands and the second is voiced later. Use a single timeline for when the second intention formed.
-/
namespace Talmud.SuccessiveDesignations
open Catalog

def test (v : Person) (first thought second : Nat) := v=«rabbi-yose-b-chalafta» ∧ first<second ∧ thought≤first

theorem gap (f t s : Nat) (h : f<s)  :
    ¬test «rabbi-yose-b-chalafta» f t s ↔ f<t := by
  simp [test] at * <;> omega

theorem delay (f t s k : Nat) (h : test «rabbi-yose-b-chalafta» f t s) :
    ¬test «rabbi-yose-b-chalafta» f (t+k) s ↔ f-t<k := by
  simp [test] at * <;> omega

end Talmud.SuccessiveDesignations
