import VerifiedTalmud.Catalog

namespace Talmud.BurialChain
open Catalog

/- SOURCE: Sotah 9b:9–10.
MODELING: The sequence of care for remains, assuming each human caretaker lived past the earlier burial and dates preserve order. No absolute dates. -/

def first (p : Person) (jacobDay : Nat) (josephDay : Nat) := p=«joseph» ∧ jacobDay<josephDay

def second (p : Person) (josephDay : Nat) (mosesDay : Nat) := p=«moses» ∧ josephDay<mosesDay

theorem twoTransitions (jacobDay : Nat) (josephDay : Nat) (mosesDay : Nat) : first «joseph» jacobDay josephDay → second «moses» josephDay mosesDay → jacobDay+2≤mosesDay := by
  unfold first second at *
  grind

theorem intervalDecomposition (jacobDay : Nat) (josephDay : Nat) (mosesDay : Nat) : first «joseph» jacobDay josephDay → second «moses» josephDay mosesDay → josephDay-jacobDay+(mosesDay-josephDay)=mosesDay-jacobDay := by
  unfold first second at *
  grind

end Talmud.BurialChain
