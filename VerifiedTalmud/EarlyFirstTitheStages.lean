import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 1:5:9. Resh Lakish bars casual consumption of tithe given in ears. Jonah’s reported distinction rejects biblical lashes before completion.
MODEL: Contrast a bar from early transfer with the later necessary threshold for biblical liability. The latter does not establish actual liability.
-/
namespace Talmud.EarlyFirstTitheStages
open Catalog

def test (v : Person) (transfer finish day : Nat) := v=«rabbi-shimon-b-lakish» ∧ transfer≤day ∨ v=«rabbi-yonah» ∧ finish≤day

theorem criterion (t f : Nat) (_h : t<f) (d : Nat) :
    test «rabbi-shimon-b-lakish» t f d ∧ ¬test «rabbi-yonah» t f d ↔ t≤d ∧ d<f := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yonah»] at * <;> grind

theorem boundary (t f d k : Nat) (_h : test «rabbi-shimon-b-lakish» t f d) (_k : ¬test «rabbi-yonah» t f d) :
    (test «rabbi-shimon-b-lakish» t f (d+k) ↔ test «rabbi-yonah» t f (d+k)) ↔ f-d≤k := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yonah»] at * <;> grind

end Talmud.EarlyFirstTitheStages
