import VerifiedTalmud.Catalog

namespace Talmud.ImmediateCollectionChallenge
open Catalog

/- SOURCE: Gittin 14a:1–4.
MODELING: Take the benefit proposal in its strong form where grace from the new creditor is necessary. Test Mar Zutra's uniform rule on otherwise eligible transfers only. -/

def benefit (delay : Prop) (transferred : Prop) := transferred → delay

def uniform (p : Person) (transferred : Prop) := p=«mar-zutra» ∧ transferred

theorem immediateCreditor (delay : Prop) (transferred : Prop) : uniform «mar-zutra» transferred → (¬benefit delay transferred ↔ ¬delay) := by
  unfold benefit uniform at *
  grind

theorem nonuniformAlternative (transferred : Prop) : benefit True transferred → benefit False transferred → ¬transferred ∧ ¬uniform «mar-zutra» transferred := by
  unfold benefit uniform at *
  grind

end Talmud.ImmediateCollectionChallenge
