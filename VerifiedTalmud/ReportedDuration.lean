import VerifiedTalmud.Catalog

namespace Talmud.ReportedDuration
open Catalog
set_option autoImplicit false

def days (p : Person) (d : Nat) := p=«shmuel-(amora)» ∧ (d=271 ∨ d=272 ∨ d=273 ∨ d=274)

theorem span (d e : Nat) (x : days «shmuel-(amora)» d) (y : days «shmuel-(amora)» e) : d≤e+3 ∧ (d=e+3 ↔ d=274 ∧ e=271) := by
  unfold days at *
  grind

theorem shift (d k : Nat) (x : days «shmuel-(amora)» d) : (days «shmuel-(amora)» (d+k) ↔ k≤274-d) ∧ (days «shmuel-(amora)» (d-k) ↔ k≤d-271) := by
  unfold days at *
  grind

end Talmud.ReportedDuration
