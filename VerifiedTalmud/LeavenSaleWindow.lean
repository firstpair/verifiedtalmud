import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 1:4:6. Rabbi Jeremiah reads morning and Rabbi Abba the fifth hour for the supervised sale.
MODEL: Compare the wait to the sixth hour in integral hour labels, assuming an earlier morning start. Model the appointments as start times and allow sale through the remaining permitted interval for comparison.
-/
namespace Talmud.LeavenSaleWindow
open Catalog

def test (v : Person) (m t : Nat) := m<5 ∧ t<6 ∧ (v=«rabbi-yirmeyah» ∧ m≤t ∨ v=«rabbi-abba» ∧ 5≤t)

theorem criterion (m t : Nat) :
    test «rabbi-yirmeyah» m t ∧ ¬test «rabbi-abba» m t ↔ m≤t ∧ t<5 := by
  simp [test,«rabbi-yirmeyah»,«rabbi-abba»] at * <;> grind

theorem boundary (m t : Nat) :
    test «rabbi-yirmeyah» m t ∧ test «rabbi-abba» m t ↔ m<5 ∧ t=5 := by
  simp [test,«rabbi-yirmeyah»,«rabbi-abba»] at * <;> grind

end Talmud.LeavenSaleWindow
