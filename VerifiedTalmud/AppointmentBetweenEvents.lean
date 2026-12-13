import VerifiedTalmud.Catalog

namespace Talmud.AppointmentBetweenEvents
open Catalog

/- SOURCE: Horayot 11a:6.
MODELING: Use the ordering in Rava's case and the contrast of Shimon's knowledge criterion with the sages' act criterion. Model promotion as permanent from its date here. -/

def knowledge (p : Person) (promotion : Nat) (notice : Nat) := p=«shimon-bar-yochai» ∧ promotion≤notice

def actRule (act : Nat) (promotion : Nat) := promotion≤act

def caseOrder (p : Person) (act : Nat) (promotion : Nat) (notice : Nat) := p=rava ∧ act<promotion ∧ promotion<notice

theorem statusDisagreement (act : Nat) (promotion : Nat) (notice : Nat) : caseOrder rava act promotion notice → knowledge «shimon-bar-yochai» promotion notice ∧ ¬actRule act promotion := by
  unfold knowledge actRule caseOrder at *
  grind

theorem disagreementWindow (act : Nat) (promotion : Nat) (notice : Nat) : act≤notice → (¬(knowledge «shimon-bar-yochai» promotion notice ↔ actRule act promotion) ↔ act<promotion ∧ promotion≤notice) := by
  unfold knowledge actRule at *
  grind

end Talmud.AppointmentBetweenEvents
