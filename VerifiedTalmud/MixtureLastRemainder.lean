import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 64a:11. Rabbi Eliezer extends permission within one kind of mixed offerings after one member has been offered while the Sages reject even a final remainder.
MODEL: Consider positive prior count and nonempty remainder in a single class. Compare only the last-item case for the Sages, tracking explicit permission rather than admissibility of other mixtures.
-/
namespace Talmud.MixtureLastRemainder
open Catalog

def test (v : Person) (b : Prop) (n k : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (b ∧ 0<k ∧ k<n)

theorem criterion (n k : Nat) (q : n=k+1) :
    test «rabbi-eliezer-b-hyrcanus» True n k ∧ ¬test «rabbi-eliezer-b-hyrcanus» False n k ↔ 2≤n := by
  simp [test] at * <;> omega

theorem boundary (n k : Nat) (h : test «rabbi-eliezer-b-hyrcanus» True n k) :
    test «rabbi-eliezer-b-hyrcanus» True n (n-1) ∧ (¬test «rabbi-eliezer-b-hyrcanus» True n (k+1) ↔ n=k+1) := by
  simp [test] at * <;> omega

end Talmud.MixtureLastRemainder
