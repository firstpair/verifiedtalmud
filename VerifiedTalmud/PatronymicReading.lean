import VerifiedTalmud.Catalog

namespace Talmud.PatronymicReading
open Catalog

/- SOURCE: Megillah 25b:10–14.
MODELING: Limit to the body of Reuben’s incident and the two Amnon formulations here. The final clause exception in the Kavul episode lies outside this model. Persons identify narrative subjects. -/

def read (p : Person) (father : Option Person) :=
  p = «reuben» ∨ (p = «amnon» ∧ father = none)
def render (p : Person) (father : Option Person) :=
  p = «amnon» ∧ father = none

theorem sameName :
    ¬∃ verdict : Person → Prop, ∀ f, verdict «amnon» ↔ read «amnon» f := by
  rintro ⟨v,h⟩
  have a := h none
  have b := h (some «king-david»)
  have ne : «amnon» ≠ «reuben» := by decide
  unfold read at *
  grind

theorem asymmetric (p : Person) (f : Option Person) :
    (read p f ∧ ¬render p f) ↔ p = «reuben» := by
  have ne : «amnon» ≠ «reuben» := by decide
  unfold read render
  grind

end Talmud.PatronymicReading
