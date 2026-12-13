import VerifiedTalmud.Catalog

namespace Talmud.ActualRefusal
open Catalog

/- SOURCE: Ketubot 36a:6.
MODELING: Rafram’s tentative reading substitutes capacity for an actual refusal. The wording objection remains unresolved, and the reporter’s generation is left open. -/

def proposed (eligible : Prop) := eligible

def literal (refused : Prop) := refused

def difference (eligible : Prop) (refused : Prop) := eligible ∧ ¬refused

theorem direction (eligible : Prop) (refused : Prop) : (refused → eligible) → ¬(literal refused ∧ ¬proposed eligible) := by
  unfold proposed literal at *
  grind

theorem substitutionCost (eligible : Prop) (refused : Prop) : (refused → eligible) → ((literal refused ↔ proposed eligible) ↔ ¬difference eligible refused) := by
  unfold proposed literal difference at *
  grind

end Talmud.ActualRefusal
