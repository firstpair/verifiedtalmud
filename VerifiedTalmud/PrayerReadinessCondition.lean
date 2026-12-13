import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 23a:5. Rabbi Shmuel bar Nahmani reports Rabbi Yonatan’s restriction when physical readiness is lacking.
MODEL: Test the necessity of readiness r for permitted prayer p, not sufficiency. Let n denote the particular unmet need and infer its incompatibility with readiness.
-/
namespace Talmud.PrayerReadinessCondition
open Catalog

def test (v w : Person) (n r p : Prop) := v=«rabbi-shmuel-b-nahmani» ∧ w=«rabbi-yonatan» ∧ ((n → ¬r) ∧ (p → r))

theorem criterion (n r : Prop) :
    test «rabbi-shmuel-b-nahmani» «rabbi-yonatan» n r True ↔ ¬n ∧ r := by
  simp [test,«rabbi-shmuel-b-nahmani»,«rabbi-yonatan»] at * <;> grind

theorem boundary (n p : Prop) :
    test «rabbi-shmuel-b-nahmani» «rabbi-yonatan» n True p ∧ test «rabbi-shmuel-b-nahmani» «rabbi-yonatan» n False p ↔ ¬n ∧ ¬p := by
  simp [test,«rabbi-shmuel-b-nahmani»,«rabbi-yonatan»] at * <;> grind

end Talmud.PrayerReadinessCondition
