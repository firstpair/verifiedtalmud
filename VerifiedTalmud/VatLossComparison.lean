import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 8:4:4. The discussion distinguishes major loss from extra fuel cost before Rabbi Yose son of Rabbi Abun offers a reading that removes the inference.
MODEL: Test the economic distinction conditionally by a cutoff c, with fuel f too small and loss l counted. The final alternative is why this is not a binding numerical rule.
-/
namespace Talmud.VatLossComparison
open Catalog

def test (v : Person) (f l c : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ (f<c ∧ c≤l)

theorem criterion (f l c : Nat) (q : test «rebbi-yose-b-rebbu-abun» f l c) :
    f<l ∧ l-f=(c-f)+(l-c) := by
  simp [test] at * <;> grind

theorem boundary (f l : Nat) :
    test «rebbi-yose-b-rebbu-abun» f l (f+1) ↔ f<l := by
  simp [test] at * <;> grind

end Talmud.VatLossComparison
