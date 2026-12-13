import VerifiedTalmud.Catalog

namespace Talmud.ShemaPrecision
open Catalog

/- SOURCE: Berakhot 15a:6–9.
MODELING: Yose on the two isolated defects of audibility and diction. Treat the cases as disjoint observations. No inference about simultaneous defects. -/

def accepted (p : Person) (inaudible : Nat) (imprecise : Nat) := p=«rabbi-yose-b-chalafta» ∧ (inaudible+imprecise=imprecise)

theorem criterion (inaudible : Nat) (imprecise : Nat) : ¬accepted «rabbi-yose-b-chalafta» inaudible imprecise ↔ 0<inaudible := by
  unfold accepted at *
  grind

theorem consequence (inaudible : Nat) (imprecise : Nat) : ¬accepted «rabbi-yose-b-chalafta» (inaudible+1) imprecise ∧ (accepted «rabbi-yose-b-chalafta» inaudible (imprecise+1) ↔ accepted «rabbi-yose-b-chalafta» inaudible imprecise) := by
  unfold accepted at *
  grind

end Talmud.ShemaPrecision
