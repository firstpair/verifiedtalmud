import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 26b:10-13. The proposed reversal of Rabbi Meir and Rabbi Yehuda is tested against Rabbi Yehuda’s independent exclusion.
MODEL: Use the two choices in the stated town only. Let r indicate the reversal and s selection of the Samaritan. Test consistency against the independent rejection of the other choice without resolving Rabbi Meir’s separate difficulty.
-/
namespace Talmud.ReversalConsistency
open Catalog

def test (v : Person) (r s : Prop) := (v=«rabbi-meir» ∧ (s ↔ r)) ∨ (v=«rabbi-yehudah-b-ilai» ∧ (s ↔ ¬r))

theorem criterion (r s : Prop) :
    test «rabbi-meir» r s ↔ ¬test «rabbi-yehudah-b-ilai» r s := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (r s : Prop) (q : test «rabbi-yehudah-b-ilai» r s) (h : s) :
    ¬r ∧ test «rabbi-meir» r False ∧ ¬test «rabbi-yehudah-b-ilai» True s := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.ReversalConsistency
