import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 2b:9-10. Rabbi Shimon’s exemption for misuse is limited to altar offerings. Rabbi Yose takes the stricter view.
MODEL: Restrict to the donor class in the baraita. Count independent instances of benefit, not amounts.
-/
namespace Talmud.DonorScope
open Catalog

def test (v : Person) (altar maintenance : Nat) := maintenance+(if v=«rabbi-yose-b-chalafta» then altar else 0)

theorem gap (a b : Nat) :
    test «rabbi-yose-b-chalafta» a b-test «shimon-bar-yochai» a b=a := by
  simp [test,«shimon-bar-yochai»,«rabbi-yose-b-chalafta»] at * <;> omega

theorem reclassify (a b n : Nat) (h : n≤a) :
    test «shimon-bar-yochai» (a-n) (b+n)=test «shimon-bar-yochai» a b+n ∧ test «rabbi-yose-b-chalafta» (a-n) (b+n)=test «rabbi-yose-b-chalafta» a b := by
  simp [test,«shimon-bar-yochai»,«rabbi-yose-b-chalafta»] at * <;> omega

end Talmud.DonorScope
