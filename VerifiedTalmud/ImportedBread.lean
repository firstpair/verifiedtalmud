import VerifiedTalmud.Catalog

namespace Talmud.ImportedBread
open Catalog

/- SOURCE: Jerusalem Talmud Challah 2:1:2.
MODELING: Under Judah’s report compare eligible domestic and imported units in the Land. Each counted unit independently reaches the requisite size. -/

def origin (p : Person) (native : Nat) (due : Nat) := p=Person.eliezer ∧ due=native

def place (p : Person) (foreign : Nat) (native : Nat) (due : Nat) := p=Person.akiva ∧ due=native+foreign

theorem agreementDomain (foreign : Nat) (native : Nat) (due : Nat) : origin Person.eliezer native due ∧ place Person.akiva foreign native due ↔ foreign=0 ∧ due=native := by
  unfold origin place at *
  grind

theorem recoveringImports (foreign : Nat) (native : Nat) (due : Nat) : place Person.akiva foreign native due → due-native=foreign ∧ (¬origin Person.eliezer native due ↔ 0<foreign) := by
  unfold origin place at *
  grind

end Talmud.ImportedBread
