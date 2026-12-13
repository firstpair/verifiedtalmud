import VerifiedTalmud.Catalog

namespace Talmud.AramGenealogy
open Catalog
set_option autoImplicit false

def idiom (p : Person) := p = «ben-hadad-i» ∨ p = «haman»

def explains (reader subject : Person) (lineage : Prop) :=
  lineage ∨ (reader = «rabbi-shimon-b-lakish» ∧ idiom subject)

theorem both_examples (a b : Prop) :
    explains «rabbi-shimon-b-lakish» «ben-hadad-i» a ∧
    explains «rabbi-shimon-b-lakish» «haman» b := by
  simp [explains,idiom]

theorem criterion (s : Person) :
    (∀ l, explains «rabbi-shimon-b-lakish» s l → l) ↔
    s ≠ «ben-hadad-i» ∧ s ≠ «haman» := by
  unfold explains idiom
  constructor
  · intro h
    have n := h False
    grind
  · grind

end Talmud.AramGenealogy
