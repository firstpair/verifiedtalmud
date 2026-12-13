import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 101b:17. Rav Yehuda’s trust in Rav Shmuel bar Yehuda is applied to impairing a document rather than taking money.
MODEL: Count one trusted testimony plus n others. Track only the two-witness numerical requirement for extraction, with i for impairment and e for meeting the numerical test.
-/
namespace Talmud.ReliableWitnessLimit
open Catalog

def test (v w : Person) (i e : Prop) (n : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav-shmuel-b-yehudah» ∧ (i ∧ (e ↔ 2≤1+n))

theorem criterion (i e : Prop) (n : Nat) (h : test «rav-yehudah-b-yechezkel» «rav-shmuel-b-yehudah» i e n) :
    (i ∧ ¬e ↔ n=0) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-shmuel-b-yehudah»] at * <;> grind

theorem boundary (i e : Prop) (n q : Nat) (h : test «rav-yehudah-b-yechezkel» «rav-shmuel-b-yehudah» i e n) (k : ¬e) :
    test «rav-yehudah-b-yechezkel» «rav-shmuel-b-yehudah» i True (n+q) ↔ 0<q := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-shmuel-b-yehudah»] at * <;> grind

end Talmud.ReliableWitnessLimit
