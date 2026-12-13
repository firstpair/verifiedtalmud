import VerifiedTalmud.Catalog

namespace Talmud.PassoverReversal
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 3:9:3.
MODELING: Compare Meir’s attributed endpoint in the opening citation to the inverted house tradition. Use exclusive endpoints and leave Abin’s interpretation of the period separate. -/

def opening (p : Person) (start : Nat) (day : Nat) := p=«rabbi-meir» ∧ day<start

def variant (p : Person) (finish : Nat) (day : Nat) := p=«rabbi-meir» ∧ day<finish

theorem contestedInterval (start : Nat) (finish : Nat) (day : Nat) : variant «rabbi-meir» finish day ∧ ¬opening «rabbi-meir» start day ↔ start≤day ∧ day<finish := by
  unfold opening variant at *
  grind

theorem beforeAndAfter (start : Nat) (finish : Nat) (day : Nat) : start≤finish → ((opening «rabbi-meir» start day ↔ variant «rabbi-meir» finish day) ↔ day<start ∨ finish≤day) := by
  unfold opening variant at *
  grind

end Talmud.PassoverReversal
