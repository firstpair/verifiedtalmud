import VerifiedTalmud.Catalog

namespace Talmud.FoldDeficit
open Catalog

/- SOURCE: Gittin 81b:11–12.
MODELING: Assume each candidate can complete one fold and count only additional signers. Eligible denotes relatives qualified elsewhere under Rabbi Akiva. -/

def benNannas (folds : Nat) (witnesses : Nat) (eligible : Nat) (other : Nat) := witnesses<folds ∧ folds≤witnesses+eligible+other

def akiva (p : Person) (folds : Nat) (witnesses : Nat) (eligible : Nat) := p=Person.akiva ∧ witnesses<folds ∧ folds≤witnesses+eligible

theorem differenceInCompletion (folds : Nat) (witnesses : Nat) (eligible : Nat) (other : Nat) : benNannas folds witnesses eligible other ∧ ¬akiva Person.akiva folds witnesses eligible ↔ eligible<folds-witnesses ∧ folds-witnesses≤eligible+other := by
  unfold benNannas akiva at *
  grind

theorem oneBareFold (folds : Nat) (witnesses : Nat) (eligible : Nat) : folds=witnesses+1 → (akiva Person.akiva folds witnesses eligible ↔ 0<eligible) := by
  unfold akiva at *
  grind

end Talmud.FoldDeficit
