import VerifiedTalmud.Catalog

namespace Talmud.TermCompletion
open Catalog

/- SOURCE: Nazir 40a:2–4.
MODELING: Rabbi’s reading of the end of the term. Model only the onset of the requirement for the final observance, with the end tick as the first eligible instant. No ruling on interim infractions. -/

def finalStage (p : Person) (start : Nat) (length : Nat) (now : Nat) := p=rabi ∧ (start+length≤now)

theorem criterion (start : Nat) (length : Nat) (now : Nat) : finalStage rabi start length now ∧ ¬finalStage rabi start (length+1) now ↔ now=start+length := by
  unfold finalStage at *
  grind

theorem consequence (start : Nat) (length : Nat) (now : Nat) (n : Nat) : finalStage rabi (start+n) length now ↔ finalStage rabi start (length+n) now := by
  unfold finalStage at *
  grind

end Talmud.TermCompletion
