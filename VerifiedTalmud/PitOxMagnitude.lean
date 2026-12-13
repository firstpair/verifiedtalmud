import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 1:1:8. Rabbi Shmuel bar Yitzḥak’s reported argument transfers liability from the pit but raises the problem of full versus half damages.
MODEL: Use half-units. Compare transfer of positive liability with transferring its magnitude. Hold the pit liable in full.
-/
namespace Talmud.PitOxMagnitude
open Catalog

def test (v : Person) (loss ox : Nat) (strong : Prop) := v=«rabbi-shmuel-b-yitzhak» ∧ 0<loss ∧ 0<ox ∧ ox≤2*loss ∧ (strong → ox=2*loss)

theorem criterion (l o : Nat) :
    test «rabbi-shmuel-b-yitzhak» l o False ∧ ¬test «rabbi-shmuel-b-yitzhak» l o True ↔ 0<o ∧ o<2*l := by
  simp [test] at * <;> grind

theorem boundary (l : Nat) :
    test «rabbi-shmuel-b-yitzhak» l l False ∧ ¬test «rabbi-shmuel-b-yitzhak» l l True ↔ l>0 := by
  simp [test] at * <;> grind

end Talmud.PitOxMagnitude
