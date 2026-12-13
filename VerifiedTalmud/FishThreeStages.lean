import VerifiedTalmud.Catalog

namespace Talmud.FishThreeStages
open Catalog

/- SOURCE: Chullin 75a:4–5.
MODELING: Assume capture precedes loss of viability, followed by death. Akiva's test is contrasted with the schools' tests. The intermediate interval models Yohanan's case. -/

def stages (catchTime : Nat) (loss : Nat) (death : Nat) := catchTime≤loss ∧ loss≤death

def akiva (p : Person) (loss : Nat) (now : Nat) := p=Person.akiva ∧ loss≤now

theorem separateFromHillelSchool (catchTime : Nat) (loss : Nat) (death : Nat) (now : Nat) : stages catchTime loss death → (akiva Person.akiva loss now ∧ ¬death≤now ↔ catchTime≤now ∧ loss≤now ∧ now<death) := by
  unfold stages akiva at *
  grind

theorem emptyFirstDisagreement (catchTime : Nat) (loss : Nat) (death : Nat) : stages catchTime loss death → ((∀ t : Nat, catchTime≤t ↔ akiva Person.akiva loss t) ↔ catchTime=loss) := by
  unfold stages akiva
  intro h
  constructor
  · intro a
    have b := a catchTime
    grind
  · grind

end Talmud.FishThreeStages
