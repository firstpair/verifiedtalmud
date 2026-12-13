import VerifiedTalmud.Catalog

namespace Talmud.KetubahText
open Catalog

/- SOURCE: Bava Metzia 18a:4–5.
MODELING: Abaye’s objection tests whether the divorce document itself answers the amount question. Restrict to the hundred and two-hundred alternatives. -/

def ketubahText (p : Person) (amount : Nat) (written : Prop) := p=abaye ∧ (¬written ∧ (amount=100 ∨ amount=200))

theorem criterion (written : Prop) : ketubahText abaye 100 written ∧ ketubahText abaye 200 written ↔ ¬written := by
  unfold ketubahText at *
  grind

theorem consequence (amount : Nat) (written : Prop) (h : ketubahText abaye amount written) (b : Nat) (k : ketubahText abaye b written) (u : amount<b) : b-amount=100 := by
  unfold ketubahText at *
  grind

end Talmud.KetubahText
