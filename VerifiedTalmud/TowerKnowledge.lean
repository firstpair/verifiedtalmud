import VerifiedTalmud.Catalog

namespace Talmud.TowerKnowledge
open Catalog
set_option autoImplicit false

def objection (p : Person) (locked lost located : Prop) :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ locked ∧ lost ∧ ¬located

theorem open_question (locked lost : Prop) :
    (∃ k : Prop, objection «rabbi-eliezer-b-hyrcanus» locked lost k) ↔ locked ∧ lost := by
  constructor
  · rintro ⟨k,_,a,b,_⟩
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨False,rfl,a,b,id⟩

theorem evidence (k k' : Prop) (h : k → k') :
    objection «rabbi-eliezer-b-hyrcanus» True True k' → objection «rabbi-eliezer-b-hyrcanus» True True k := by
  unfold objection
  grind

end Talmud.TowerKnowledge
