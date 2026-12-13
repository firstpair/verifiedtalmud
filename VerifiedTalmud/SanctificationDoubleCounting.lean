import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 32b:9-11. Rav Aha son of Rava rejects combining Rav Hisda’s reading of Rabbi with Rav Aha bar Yaakov’s universal post-dressing requirement.
MODEL: Under the proposed combination count two sanctifications before dressing plus one afterwards per change. Compare to the two-per-change count without double counting a shared event.
-/
namespace Talmud.SanctificationDoubleCounting
open Catalog

def test (v w : Person) (n b t : Nat) := v=«rav-chisda» ∧ w=«rav-aha-b-yaakov» ∧ (b=2*n ∧ t=b+n)

theorem criterion (n b t : Nat) (h : test «rav-chisda» «rav-aha-b-yaakov» n b t) :
    (t=15 ↔ n=5 ∧ b=10) := by
  simp [test,«rav-chisda»,«rav-aha-b-yaakov»] at * <;> grind

theorem boundary (n b t : Nat) (h : test «rav-chisda» «rav-aha-b-yaakov» n b t) :
    (b=t ↔ n=0) ∧ t-b=n := by
  simp [test,«rav-chisda»,«rav-aha-b-yaakov»] at * <;> grind

end Talmud.SanctificationDoubleCounting
