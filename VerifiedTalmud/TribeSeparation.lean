import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 80a:2-3. Rabbi Shimon keeps the single impure tribe separate. Rabbi Yehuda rejects dividing the communal offering.
MODEL: Fix one impure tribe and at least one pure tribe. Count tribes in the impurity arrangement, not individual persons.
-/
namespace Talmud.TribeSeparation
open Catalog

def test (v : Person) (pure included : Nat) := included=(if v=«shimon-bar-yochai» then 1 else pure+1)

theorem gap (p a b : Nat) (h : test «shimon-bar-yochai» p a) (k : test «rabbi-yehudah-b-ilai» p b) :
    b-a=p ∧ (a=b ↔ p=0) := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> omega

theorem growth (p a b k : Nat) (h : test «shimon-bar-yochai» p a) (x : test «rabbi-yehudah-b-ilai» p b) :
    test «shimon-bar-yochai» (p+k) a ∧ test «rabbi-yehudah-b-ilai» (p+k) (b+k) := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> omega

end Talmud.TribeSeparation
