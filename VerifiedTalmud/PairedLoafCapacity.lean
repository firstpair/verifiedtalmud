import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 92b:12. Rabbi Meir, Rabbi Yehuda and Rabbi Shimon disagree about carrying the mass jointly.
MODEL: Take two carriers of the same positive individual capacity c and a load n carried together. Model feasibility by additive capacity and compare predictions p for liability, excluding asymmetric assistance.
-/
namespace Talmud.PairedLoafCapacity
open Catalog

def test (v : Person) (p : Prop) (c n : Nat) := 0<c ∧ 0<n ∧ n≤2*c ∧ (v=«rabbi-meir» ∧ p ∨ v=«rabbi-yehudah-b-ilai» ∧ (p ↔ c<n) ∨ v=«shimon-bar-yochai» ∧ ¬p)

theorem criterion (c n : Nat) (q : test «rabbi-meir» True c n) :
    (test «rabbi-yehudah-b-ilai» True c n ↔ c<n) ∧ (test «rabbi-yehudah-b-ilai» False c n ↔ n≤c) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (c n k : Nat) (q : test «rabbi-yehudah-b-ilai» False c n) :
    test «rabbi-yehudah-b-ilai» True c (n+k) ∧ test «shimon-bar-yochai» False c (n+k) ↔ c-n<k ∧ k≤2*c-n := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.PairedLoafCapacity
