import VerifiedTalmud.Catalog

namespace Talmud.StatueEmblems
open Catalog
set_option autoImplicit false

def broad (p : Person) (emblem other : Prop) :=
  p = «rabbi-meir» ∨ emblem ∨ (p = «rabban-shimon-b-gamliel-(ii)» ∧ other)

theorem empty (e o : Prop) :
    (broad «rabbi-meir» e o ∧ ¬broad «rabban-shimon-b-gamliel-(ii)» e o) ↔ ¬e ∧ ¬o := by
  have h : «rabbi-meir» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold broad
  grind

theorem otherObject (e o : Prop) :
    (broad «rabban-shimon-b-gamliel-(ii)» e o ∧ ¬e) ↔ o ∧ ¬e := by
  have h : «rabbi-meir» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold broad
  grind

end Talmud.StatueEmblems
