import VerifiedTalmud.Catalog

namespace Talmud.PavedPath
open Catalog
set_option autoImplicit false

/- A reported practice, a bridge from the stricter exemplar, and a
   separate dispute over qualification of the stones as offerings. -/
def follows (speaker exemplar : Person) (walk others : Prop) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ exemplar = «rabbi-menachem-b-simai» ∧
  walk ∧ (walk → others)

def restriction (offering pass : Prop) := offering → ¬pass

theorem necessary_distinction (w p q : Prop)
    (h : follows «rabbi-yochanan-b-napacha» «rabbi-menachem-b-simai» w p)
    (rule : restriction q p) : ¬q :=
  fun hq => rule hq (h.2.2.2 h.2.2.1)

theorem parallel (w p : Prop) (h : w) (hp : p)
    (offering temple : Prop) (needs : offering → temple) (absent : ¬temple) :
    follows «rabbi-yochanan-b-napacha» «rabbi-menachem-b-simai» w p ∧
      restriction offering p :=
  ⟨⟨rfl,rfl,h,fun _ => hp⟩,fun q => False.elim (absent (needs q))⟩

theorem conduct_alone :
    ∃ w p q, w ∧ q ∧ restriction q p ∧
      ¬follows «rabbi-yochanan-b-napacha» «rabbi-menachem-b-simai» w p := by
  exact ⟨True,False,True,trivial,trivial,fun _ => id,fun h => h.2.2.2 trivial⟩

end Talmud.PavedPath
