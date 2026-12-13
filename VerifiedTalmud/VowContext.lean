import VerifiedTalmud.Catalog

namespace Talmud.VowContext
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 1:1:4.
MODELING: Separate the context attributed to Yohanan from the interpretation attributed to Samuel. The uncertainty about ridicule is an anonymous question. Treat an available interpretation as evidence within the example, not as a ruling on other words. -/

def context (p : Person) (passing : Prop) := p = «rabbi-yochanan-b-napacha» ∧ passing
def candidate (p : Person) (passing beauty imitation : Prop) :=
  context p passing ∧ (beauty → imitation)
def resolution (source reader : Person) (passing beauty : Prop) :=
  context source passing ∧ (beauty → reader = «shmuel-(amora)»)

theorem sensitive (b v : Prop) :
    (resolution «rabbi-yochanan-b-napacha» «shmuel-(amora)» v b ∧
      ¬ candidate «rabbi-yochanan-b-napacha» v b False) ↔ v ∧ b := by
  unfold candidate resolution context
  grind

theorem independent (b v : Prop) :
    (∀ i j, candidate «rabbi-yochanan-b-napacha» v b i ↔
        candidate «rabbi-yochanan-b-napacha» v b j) ↔ ¬v ∨ ¬b := by
  constructor
  · intro k
    have := k True False
    unfold candidate context at this
    grind
  · unfold candidate context
    grind

theorem favorable (b v : Prop) :
    resolution «rabbi-yochanan-b-napacha» «shmuel-(amora)» v b ↔
      ∃ i, candidate «rabbi-yochanan-b-napacha» v b i := by
  constructor
  · exact fun h => ⟨True,h.1,fun _ => trivial⟩
  · rintro ⟨_,a,_⟩
    exact ⟨a,fun _ => rfl⟩

end Talmud.VowContext
