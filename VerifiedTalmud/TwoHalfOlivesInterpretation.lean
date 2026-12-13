import VerifiedTalmud.Catalog

namespace Talmud.TwoHalfOlivesInterpretation
open Catalog

/- SOURCE: Chullin 124a:23–24.
MODELING: Use the latter-clause transmission of Yohanan's qualification for Yishmael, assuming only the two sources of separation considered. Compare Akiva with regard to the given two halves. -/

def qualified (p : Person) (natural : Prop) (carry : Prop) (touch : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (carry ↔ natural) ∧ ¬touch

def akiva (p : Person) (carry : Prop) (touch : Prop) := p=Person.akiva ∧ ¬carry ∧ ¬touch

theorem onlySeparatingInput (natural : Prop) (carry : Prop) (touch : Prop) : qualified «rabbi-yochanan-b-napacha» natural carry touch → (¬akiva Person.akiva carry touch ↔ natural) ∧ ¬touch := by
  unfold qualified akiva at *
  grind

theorem recoveringTheSource (natural : Prop) (carry : Prop) (touch : Prop) : qualified «rabbi-yochanan-b-napacha» natural carry touch ∨ akiva Person.akiva carry touch → carry ∨ touch → natural ∧ carry ∧ ¬touch ∧ ¬akiva Person.akiva carry touch := by
  unfold qualified akiva at *
  grind

end Talmud.TwoHalfOlivesInterpretation
