import VerifiedTalmud.Catalog

namespace Talmud.TwoAssetTeachings
open Catalog

/- SOURCE: Ketubot 84a:14–15.
MODELING: The two flags denote whether Tarfon and Akiva disagree on loans and deposits. Compare the Gemara's counterfactual incomplete teachings without presupposing a transfer between asset types. -/

def loanOnly (p : Person) (loanDiff : Prop) := p=«rabbi-tarfon» ∧ loanDiff

def depositOnly (p : Person) (depositDiff : Prop) := p=Person.akiva ∧ depositDiff

def complete (loanDiff : Prop) (depositDiff : Prop) := loanDiff ∧ depositDiff

theorem loanEvidenceInsufficient (loanDiff : Prop) (depositDiff : Prop) : loanOnly «rabbi-tarfon» loanDiff → (complete loanDiff depositDiff ↔ depositDiff) := by
  unfold loanOnly complete at *
  grind

theorem independentCases  : loanOnly «rabbi-tarfon» True ∧ ¬complete True False ∧ depositOnly Person.akiva True ∧ ¬complete False True := by
  unfold loanOnly depositOnly complete at *
  grind

end Talmud.TwoAssetTeachings
