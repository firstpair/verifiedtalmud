import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 13:2:7. Rabbi Haggai distinguishes maintenance by the father from maintenance by a stranger while Rabbi Yose excludes both.
MODEL: Separate otherwise recoverable amounts according to provider. Leave the later analogy open.
-/
namespace Talmud.FatherSupportException
open Catalog

def test (v : Person) (f s n : Nat) := v=«rabbi-haggai» ∧ (n=f ∧ n≤f+s)

theorem criterion (f s n : Nat) (h : test «rabbi-haggai» f s n) :
    f+s-n=s ∧ (n=0 ↔ f=0) := by
  simp [test] at * <;> grind

theorem boundary (f s n k : Nat) (h : test «rabbi-haggai» f s n) (q : k≤s) :
    test «rabbi-haggai» (f+k) (s-k) (n+k) := by
  simp [test] at * <;> grind

end Talmud.FatherSupportException
