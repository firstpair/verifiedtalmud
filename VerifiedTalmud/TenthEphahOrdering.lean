import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 7:3:4. The bracketed Rabbi Yohanan attribution and Resh Lakish reverse division and dedication.
MODEL: Order two distinct operations within a time window and leave the fate of the unused portion outside the model.
-/
namespace Talmud.TenthEphahOrdering
open Catalog

def test (v : Person) (s d : Nat) := v=«rabbi-yochanan-b-napacha» ∧ s<d ∨ v=«rabbi-shimon-b-lakish» ∧ d<s

theorem criterion (s d : Nat) :
    (test «rabbi-yochanan-b-napacha» s d ∨ test «rabbi-shimon-b-lakish» s d) ∧ ¬(test «rabbi-yochanan-b-napacha» s d ∧ test «rabbi-shimon-b-lakish» s d) ↔ s≠d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (s d k : Nat) (h : test «rabbi-yochanan-b-napacha» s d) :
    test «rabbi-shimon-b-lakish» (s+k) d ↔ d-s<k := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.TenthEphahOrdering
