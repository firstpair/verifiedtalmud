import VerifiedTalmud.Catalog

namespace Talmud.InterveningVessel
open Catalog

/- SOURCE: Bava Metzia 102a:13–15.
MODELING: Read Rava's statement in light of the answer distinguishing the intervening vessel from the open-air purse question. Leave the latter unresolved. -/

def narrow (p : Person) (willRest : Prop) (intervenes : Prop) (counts : Prop) := p=rava ∧ (¬willRest ∧ intervenes → ¬counts)

def broad (willRest : Prop) (counts : Prop) := ¬willRest → ¬counts

theorem whereGeneralizingChangesTheClaim (willRest : Prop) (intervenes : Prop) (counts : Prop) : narrow rava willRest intervenes counts ∧ ¬broad willRest counts ↔ ¬willRest ∧ ¬intervenes ∧ counts := by
  unfold narrow broad at *
  grind

theorem openairUncertainty (willRest : Prop) : ¬willRest → narrow rava willRest False True ∧ narrow rava willRest False False ∧ ¬narrow rava willRest True True := by
  unfold narrow at *
  grind

end Talmud.InterveningVessel
