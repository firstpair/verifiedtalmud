import VerifiedTalmud.Catalog

namespace Talmud.InsertingHavdalah
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 5:2:1.
MODELING: Compare insertion as a separate fourth blessing with integration into thanksgiving. Assume all other blessings stay in order and the sequence has at least three. -/

def inserted (p : Person) (current : Nat) (total : Nat) (slot : Nat) := p=Person.akiva ∧ 3≤current ∧ total=current+1 ∧ slot=4

def integrated (p : Person) (current : Nat) (total : Nat) := p=Person.eliezer ∧ total=current

theorem noCommonLength (current : Nat) (total : Nat) (slot : Nat) : integrated Person.eliezer current total → ¬inserted Person.akiva current total slot := by
  unfold inserted integrated at *
  grind

theorem laterPositions (current : Nat) (total : Nat) (slot : Nat) : inserted Person.akiva current total slot → ∀ i, 3<i → i≤current → slot<i+1 ∧ i+1≤total := by
  unfold inserted at *
  grind

end Talmud.InsertingHavdalah
