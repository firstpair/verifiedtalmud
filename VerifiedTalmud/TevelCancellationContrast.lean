import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 4:1:5. Resh Lakish reports Hizkiyah’s majority cancellation and Rabbi Yohanan denies cancellation.
MODEL: Test the majority route alone, requiring positive tevel and excluding separate designation issues.
-/
namespace Talmud.TevelCancellationContrast
open Catalog

def test (v : Person) (t u : Nat) := v=«rabbi-shimon-b-lakish» ∧ 0<t ∧ t<u ∨ v=«rabbi-yochanan-b-napacha» ∧ False

theorem criterion (t u : Nat) :
    test «rabbi-shimon-b-lakish» t u ∧ ¬test «rabbi-yochanan-b-napacha» t u ↔ 1≤t ∧ t+1≤u := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (t u : Nat) (h : test «rabbi-shimon-b-lakish» t u) :
    test «rabbi-shimon-b-lakish» t (u-1) ↔ t+2≤u := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TevelCancellationContrast
