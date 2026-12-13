import VerifiedTalmud.Catalog

namespace Talmud.LaterRelief
open Catalog

/- SOURCE: Moed Katan 9b:15–17.
MODELING: Confine the reasoning to the objection from debt repayment. The Rabbis expect later relief. Ravina instead allows persistent distress, while Nahman bar Isaac restricts the analogy by context. -/

def collection (p : Person) (immediate : Prop) (later : Prop) (regard : Prop) := p=«rabbi-yehudah-b-ilai» ∧ immediate ∧ ¬(later ∧ regard)

def festivalScope (p : Person) (festival : Prop) (regard : Prop) := p=«rav-nahman-b-yitzhak» ∧ (festival → regard)

theorem whatTheObjectionRequires (immediate : Prop) (later : Prop) : immediate → ((∀ policy : Prop, collection «rabbi-yehudah-b-ilai» immediate later policy → ¬policy) ↔ later) := by
  unfold collection
  intro hi
  constructor
  · intro h
    have := h True
    grind
  · grind

theorem distinctReplies (immediate : Prop) (later : Prop) (festival : Prop) (regard : Prop) : collection «rabbi-yehudah-b-ilai» immediate later regard → festivalScope «rav-nahman-b-yitzhak» festival regard → ((later → ¬festival) ∧ (¬later → collection «rabbi-yehudah-b-ilai» immediate later True)) := by
  unfold collection festivalScope at *
  grind

end Talmud.LaterRelief
