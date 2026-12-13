import VerifiedTalmud.Catalog

namespace Talmud.MordecaiThreeNames
open Catalog

/- SOURCE: Megillah 12b:16–17.
MODELING: Model the baraita's three descriptions of Mordecai as referring to him rather than requiring three distinct successive ancestors. Numeric identifiers distinguish referents, not ranks. -/

def epithets (p : Person) (hero : Nat) (first : Nat) (second : Nat) (third : Nat) := p=«mordekhai» ∧ first=hero ∧ second=hero ∧ third=hero

def lineage (first : Nat) (second : Nat) (third : Nat) := first≠second ∧ second≠third

theorem incompatibleReadings (hero : Nat) (first : Nat) (second : Nat) (third : Nat) : epithets «mordekhai» hero first second third → ¬lineage first second third := by
  unfold epithets lineage at *
  grind

theorem uniquenessOfSubject (first : Nat) (second : Nat) (third : Nat) : (∃ h : Nat, epithets «mordekhai» h first second third) ↔ first=second ∧ second=third := by
  unfold epithets
  constructor
  · grind
  · intro h
    exact ⟨first,by grind⟩

end Talmud.MordecaiThreeNames
