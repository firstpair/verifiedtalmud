import VerifiedTalmud.Catalog

namespace Talmud.TenderRiskClasses
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 4:4:8.
MODELING: Use Ulla bar Ishmael's two explanations for withholding public announcement on the listed classes alone. Treat them as disjoint inputs. -/

def flight (p : Person) (slave : Prop) := p=«ulla-bar-yishmael» ∧ slave

def theft (p : Person) (document : Prop) (movable : Prop) := p=«ulla-bar-yishmael» ∧ (document ∨ movable)

theorem omittedDocuments (slave : Prop) (document : Prop) (movable : Prop) : (flight «ulla-bar-yishmael» slave ∨ theft «ulla-bar-yishmael» document movable) ∧ ¬(slave ∨ movable) ↔ document ∧ ¬slave ∧ ¬movable := by
  unfold flight theft at *
  grind

theorem oneReasonAtATime (slave : Prop) (document : Prop) (movable : Prop) : (slave ∨ document ∨ movable) → ¬(slave ∧ (document ∨ movable)) → (flight «ulla-bar-yishmael» slave ↔ ¬theft «ulla-bar-yishmael» document movable) := by
  unfold flight theft at *
  grind

end Talmud.TenderRiskClasses
