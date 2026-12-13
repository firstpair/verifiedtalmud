import VerifiedTalmud.Catalog

namespace Talmud.KenazStepfamily
open Catalog

/- SOURCE: Sotah 11b:23–24.
MODELING: Paternal identifiers are abstract. Rava’s stepson answer distinguishes parentage from belonging to the same household. Assume distinct fathers as in English. -/

def answer (p : Person) (hezron : Nat) (kenaz : Nat) (father : Nat) := p=rava ∧ father=hezron ∧ hezron≠kenaz

def literal (kenaz : Nat) (father : Nat) := father=kenaz

theorem literalConflict (hezron : Nat) (kenaz : Nat) (father : Nat) : answer rava hezron kenaz father → ¬literal kenaz father := by
  unfold answer literal at *
  grind

theorem householdRelation (hezron : Nat) (kenaz : Nat) (father : Nat) : answer rava hezron kenaz father → (father=kenaz ∨ father=hezron) ∧ ¬literal kenaz father := by
  unfold answer literal at *
  grind

end Talmud.KenazStepfamily
