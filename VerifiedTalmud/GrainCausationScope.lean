import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 2:5:3. Resh Lakish and Rabbi Yohanan contrast direct attribution at every unit with a continuous causal account.
MODEL: Test a positive batch size, count directly affected units and allow a common causal chain for the broader argument. Do not infer damages amounts.
-/
namespace Talmud.GrainCausationScope
open Catalog

def test (v : Person) (g : Prop) (n d : Nat) := 0<n ∧ d≤n ∧ (v=«rabbi-shimon-b-lakish» ∧ d=n ∨ v=«rabbi-yochanan-b-napacha» ∧ g)

theorem criterion (g : Prop) (n d : Nat) :
    test «rabbi-yochanan-b-napacha» g n d ∧ ¬test «rabbi-shimon-b-lakish» g n d ↔ g ∧ d<n := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (g : Prop) (n d k : Nat) (h : test «rabbi-yochanan-b-napacha» g n d) :
    test «rabbi-shimon-b-lakish» g n (d+k) ↔ k=n-d := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.GrainCausationScope
