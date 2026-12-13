import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 11b:14. Rabbah bar Shmuel reports agreement with Rabbi Meir at ten handbreadths of upright support.
MODEL: Read ten as the minimum for agreement within the arched gateways under discussion. Hold other dimensions fixed.
-/
namespace Talmud.ArchSupportAgreement
open Catalog

def test (v w : Person) (r : Prop) (n : Nat) := v=«rabbah-bar-shmuel» ∧ w=«rabbi-meir» ∧ (r ∨ 10≤n)

theorem criterion (n k : Nat) :
    test «rabbah-bar-shmuel» «rabbi-meir» True n ∧ ¬test «rabbah-bar-shmuel» «rabbi-meir» False n ∧ test «rabbah-bar-shmuel» «rabbi-meir» False (n+k) ↔ n<10 ∧ 10-n≤k := by
  simp [test,«rabbah-bar-shmuel»,«rabbi-meir»] at * <;> grind

theorem boundary (n : Nat) :
    test «rabbah-bar-shmuel» «rabbi-meir» False n ∧ ¬test «rabbah-bar-shmuel» «rabbi-meir» False (n-1) ↔ n=10 := by
  simp [test,«rabbah-bar-shmuel»,«rabbi-meir»] at * <;> grind

end Talmud.ArchSupportAgreement
