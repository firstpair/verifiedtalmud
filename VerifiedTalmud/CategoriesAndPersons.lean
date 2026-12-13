import VerifiedTalmud.Catalog

namespace Talmud.CategoriesAndPersons
open Catalog

/- SOURCE: Keritot 15a:6–9.
MODELING: Compare counting separate people and counting distinct prohibitions in Rabbi Akiva's question. Use a variable number of labels for the one-person reconstruction to avoid deciding whether the abbreviated text retains all three. -/

def puzzle (p : Person) (people : Nat) (kinds : Nat) := p=Person.akiva ∧ people=1 ∧ 1<kinds

def perPerson (people : Nat) (total : Nat) := total=people

def perKind (kinds : Nat) (total : Nat) := total=kinds

theorem diagnosticAnswer (people : Nat) (kinds : Nat) (total : Nat) : puzzle Person.akiva people kinds → perPerson people total ∨ perKind kinds total → (1<total ↔ perKind kinds total) := by
  unfold puzzle perPerson perKind at *
  grind

theorem literalListControl (people : Nat) (kinds : Nat) (total : Nat) : puzzle Person.akiva people kinds → ¬(perPerson people total ∧ perKind kinds total) ∧ (perPerson 3 total ↔ perKind 3 total) := by
  unfold puzzle perPerson perKind at *
  grind

end Talmud.CategoriesAndPersons
