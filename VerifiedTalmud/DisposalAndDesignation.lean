import VerifiedTalmud.Catalog

namespace Talmud.DisposalAndDesignation
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 3:3:8.
MODELING: Test the two last suggestions by tracking ownership after each act. Assume ownership is needed at both acts, starts intact, and is lost upon disposal or designation. Exclude simultaneous acts. -/

def titleAtDisposal (disposal : Nat) (designation : Nat) := ¬(designation<disposal)

def titleAtDesignation (disposal : Nat) (designation : Nat) := ¬(disposal<designation)

theorem noValidSequence (disposal : Nat) (designation : Nat) : titleAtDisposal disposal designation ∧ titleAtDesignation disposal designation ↔ designation=disposal := by
  unfold titleAtDisposal titleAtDesignation at *
  grind

theorem delayCannotCureTheDefect (d : Nat) (s lag : Nat) : (d<s → titleAtDisposal d (s+lag) ∧ ¬titleAtDesignation d (s+lag)) ∧ (s<d → titleAtDesignation (d+lag) s ∧ ¬titleAtDisposal (d+lag) s) := by
  unfold titleAtDisposal titleAtDesignation at *
  grind

end Talmud.DisposalAndDesignation
