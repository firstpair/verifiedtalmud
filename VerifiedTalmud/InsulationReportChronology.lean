import VerifiedTalmud.Catalog

namespace Talmud.InsulationReportChronology
open Catalog

/- SOURCE: Shabbat 51a:5.
MODELING: Represent Rabbi's original instruction and his acceptance of the earlier ruling relayed by Ishmael son of Yose. Use a strict ordering of report occasions around the transmission. -/

def initial (p : Person) (heard : Nat) (ban : Nat) := p=rabi ∧ ban<heard

def revised (p : Person) (heard : Nat) (permission : Nat) := p=rabi ∧ heard<permission

theorem roomToReconcile (heard : Nat) (ban : Nat) (permission : Nat) : initial rabi heard ban → revised rabi heard permission → ban+2≤permission := by
  unfold initial revised at *
  grind

theorem minimalChronology (heard : Nat) (ban : Nat) (permission : Nat) : ban+2=permission → (initial rabi heard ban ∧ revised rabi heard permission ↔ heard=ban+1) := by
  unfold initial revised at *
  grind

end Talmud.InsulationReportChronology
