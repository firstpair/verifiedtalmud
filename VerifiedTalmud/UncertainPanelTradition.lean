import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 18b:5. Rav Yehuda preserves uncertainty between Rav and Shmuel while transmitting a three-person panel rule where no expert is available.
MODEL: The reported threshold is independent of which of the two teachers originated the statement. Count distinct candidates and treat three or more as sufficient to assemble a panel of three. The ruling is conditional on absence of an expert, without specifying the alternative procedure.
-/
namespace Talmud.UncertainPanelTradition
open Catalog

def test (v : Person) (a b : Nat) := v=«rav-yehudah-b-yechezkel» ∧ 3≤a+b

theorem criterion (a b : Nat) :
    test «rav-yehudah-b-yechezkel» a b ∧ ¬test «rav-yehudah-b-yechezkel» a 0 ∧ ¬test «rav-yehudah-b-yechezkel» 0 b ↔ (a=1 ∧ b=2 ∨ a=2 ∧ b=1 ∨ a=2 ∧ b=2) := by
  simp [test] at * <;> grind

theorem boundary (a b k : Nat) (h : ¬test «rav-yehudah-b-yechezkel» a b) :
    test «rav-yehudah-b-yechezkel» (a+k) b ↔ 0<3-(a+b) ∧ 3-(a+b)≤k := by
  simp [test] at * <;> grind

end Talmud.UncertainPanelTradition
