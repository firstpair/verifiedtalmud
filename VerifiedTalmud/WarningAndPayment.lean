import VerifiedTalmud.Catalog

namespace Talmud.WarningAndPayment
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:1:7.
MODELING: Compare the intentional case on Yohanan's alternative sanctions with the combined disposition attributed to Meir. Only model the two dispositions, leaving procedure out. -/

def choice (p : Person) (warning : Prop) (pays : Prop) (otherPenalty : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (warning → otherPenalty ∧ ¬pays) ∧ (¬warning → pays ∧ ¬otherPenalty)

def combined (p : Person) (pays : Prop) (otherPenalty : Prop) := p=«rabbi-meir» ∧ pays ∧ otherPenalty

theorem noCommonDisposition (warning : Prop) (pays : Prop) (otherPenalty : Prop) : choice «rabbi-yochanan-b-napacha» warning pays otherPenalty → ¬combined «rabbi-meir» pays otherPenalty := by
  unfold choice combined at *
  grind

theorem whenPaymentIdentifiesACase (warning : Prop) (pays : Prop) (otherPenalty : Prop) : choice «rabbi-yochanan-b-napacha» warning pays otherPenalty → (pays ↔ ¬warning ∧ ¬otherPenalty) := by
  unfold choice at *
  grind

end Talmud.WarningAndPayment
