import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 5:6:3. Resh Lakish reports a staged rule while Rabbi Yohanan prohibits at every stage.
MODEL: Count the stages from zero to two and the permitted components as whole crop, straw alone or none encoded by two, one or zero.
-/
namespace Talmud.VineyardMaturationStages
open Catalog

def test (v : Person) (s n : Nat) := s≤2 ∧ (v=«rabbi-shimon-b-lakish» ∧ n+s=2 ∨ v=«rabbi-yochanan-b-napacha» ∧ n=0)

theorem criterion (s n : Nat) (h : test «rabbi-shimon-b-lakish» s n) :
    test «rabbi-yochanan-b-napacha» s n ↔ s=2 := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s t n m : Nat) (h : test «rabbi-shimon-b-lakish» s n) (q : test «rabbi-shimon-b-lakish» t m) :
    s<t ↔ m<n := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.VineyardMaturationStages
