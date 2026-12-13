import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 110b:2-3. Rava’s inference about blood invokes Rabbi Shimon’s joint ruling that the interrupted service resumes where it stopped.
MODEL: Track the credited prefix and total required applications. Test the exact remainder under resumption only, without extending outside liability to every incomplete rite.
-/
namespace Talmud.ResumptionCredit
open Catalog

def test (v w : Person) (p n r : Nat) := v=«rava» ∧ w=«shimon-bar-yochai» ∧ (p≤n ∧ p+r=n)

theorem criterion (p n r : Nat) (h : test «rava» «shimon-bar-yochai» p n r) :
    (r<n ↔ 0<p) ∧ (0<r ↔ p<n) := by
  simp [test,«rava»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (p n r k : Nat) (h : test «rava» «shimon-bar-yochai» p n r) (q : k≤r) :
    test «rava» «shimon-bar-yochai» (p+k) n (r-k) ∧ p+k+(r-k)=n := by
  simp [test,«rava»,«shimon-bar-yochai»] at * <;> grind

end Talmud.ResumptionCredit
