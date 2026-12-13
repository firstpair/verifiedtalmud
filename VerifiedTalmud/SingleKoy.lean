import VerifiedTalmud.Catalog

namespace Talmud.SingleKoy
open Catalog

/- SOURCE: Keritot 17b:14–15.
MODELING: Use the single doubtful item in Abaye’s challenge. Compare Eliezer’s example to a proposed multiple-item requirement, leaving other grounds fixed. -/

def exampleCase (p : Person) (count : Nat) (doubtful : Prop) := p=Person.eliezer ∧ doubtful ∧ count=1

def multiple (count : Nat) (doubtful : Prop) := doubtful ∧ 2≤count

theorem failure (count : Nat) (doubtful : Prop) : exampleCase Person.eliezer count doubtful → ¬multiple count doubtful := by
  unfold exampleCase multiple at *
  grind

theorem completeException (count : Nat) (doubtful : Prop) : 0<count → doubtful → (¬multiple count doubtful ↔ exampleCase Person.eliezer count doubtful) := by
  unfold exampleCase multiple at *
  grind

end Talmud.SingleKoy
