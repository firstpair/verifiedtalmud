import VerifiedTalmud.Catalog

namespace Talmud.PendingAct
open Catalog

/- SOURCE: Nazir 64b:1–4.
MODELING: Rava’s response to Abaye on the seventh day. Distinguish an act still required from waiting for sunset. This filters only the pending-act objection in the grave-of-the-depths case. -/

def pending (voice challenger : Person) (act sunset : Prop) := voice=rava ∧ challenger=abaye ∧ (act ∨ sunset) ∧ ¬act

theorem passive (a s : Prop) : pending rava abaye a s ↔ s ∧ ¬a := by
  unfold pending at *
  grind

theorem shift (s : Prop) : pending rava abaye False s ∧ ¬pending rava abaye True s ↔ s := by
  unfold pending at *
  grind

end Talmud.PendingAct
