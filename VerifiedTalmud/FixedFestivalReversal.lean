import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 64b:13-14. The baraita reverses the initial allocation of until arrival versus departure.
MODEL: Use the corrected attribution and a nonempty festival with an exclusive end. Test continuing restriction.
-/
namespace Talmud.FixedFestivalReversal
open Catalog

def test (v : Person) (a e t : Nat) := a<e ∧ (v=«rabbi-meir» ∧ t<e ∨ v=«rabbi-yose-b-chalafta» ∧ t<a)

theorem criterion (a e t : Nat) :
    test «rabbi-meir» a e t ∧ ¬test «rabbi-yose-b-chalafta» a e t ↔ a≤t ∧ t<e := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (a e t k : Nat) (q : test «rabbi-yose-b-chalafta» a e t) :
    test «rabbi-meir» a e (t+k) ∧ ¬test «rabbi-yose-b-chalafta» a e (t+k) ↔ a-t≤k ∧ k<e-t := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.FixedFestivalReversal
