import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 3:5:19. Rabbi Abba reports Rav’s moisture test and Geniva counts a visible trace.
MODEL: Assume ordered drying instants with moisture lost no later than the visible trace. Use the first dry and first invisible instants as exclusive endpoints.
-/
namespace Talmud.MoistureAndTrace
open Catalog

def test (v : Person) (m x t : Nat) := m≤x ∧ (v=«rabbi-abba» ∧ t<m ∨ v=«geniva» ∧ t<x)

theorem criterion (m x t : Nat) :
    test «geniva» m x t ∧ ¬test «rabbi-abba» m x t ↔ m≤t ∧ t<x := by
  simp [test,«rabbi-abba»,«geniva»] at * <;> grind

theorem boundary (m x : Nat) (h : m≤x) :
    (test «rabbi-abba» m x m ↔ test «geniva» m x m) ↔ x=m := by
  simp [test,«rabbi-abba»,«geniva»] at * <;> grind

end Talmud.MoistureAndTrace
