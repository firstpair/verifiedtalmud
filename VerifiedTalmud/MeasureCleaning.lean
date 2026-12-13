import VerifiedTalmud.Catalog

namespace Talmud.MeasureCleaning
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 5:5:1.
MODELING: Compare the two stated cleaning schedules for wet measures. Model periods in days with twelve months lasting Y days. Assume a common clean starting point and count completed intervals only. Use the conventional later Rabban Shimon ben Gamliel. -/

def swapped (p : Person) (days year wholesaler owner : Nat) :=
  p = «rabban-shimon-b-gamliel-(ii)» ∧ wholesaler = days / year ∧ owner = days / 30

theorem conserved (d y w o : Nat) (h : swapped «rabban-shimon-b-gamliel-(ii)» d y w o) :
    w + o = d/30 + d/y := by
  rw [h.2.1,h.2.2,Nat.add_comm]

theorem firstYear (d y w o : Nat) (lt : d < y)
    (h : swapped «rabban-shimon-b-gamliel-(ii)» d y w o) :
    w = 0 ∧ (o > w ↔ 30 ≤ d) := by
  rw [h.2.1,h.2.2,Nat.div_eq_of_lt lt]
  omega

theorem inference (d y w o : Nat) (h : swapped «rabban-shimon-b-gamliel-(ii)» d y w o) :
    (w = d/30 ∧ o = d/y) ↔ w = o := by
  rw [h.2.1,h.2.2]
  exact ⟨And.left,fun e => ⟨e,e.symm⟩⟩

end Talmud.MeasureCleaning
