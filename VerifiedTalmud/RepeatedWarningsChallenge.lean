import VerifiedTalmud.Catalog

namespace Talmud.RepeatedWarningsChallenge
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 3:1:14.
MODELING: Represent Zeira's analogy by indexing an initial act, a continuing unit and payment accrued at that unit. Test temporal separation alone, without deciding the sanctions. -/

def sequence (p : Person) (initial : Nat) (unit : Nat) (payment : Nat) := p=«rav-zera» ∧ initial≤unit ∧ payment=unit

def separated (initial : Nat) (payment : Nat) := initial<payment

def recurring (initial : Nat) (unit : Nat) (payment : Nat) := (∀ t : Nat, initial≤t → t≤unit → t≠payment)

theorem apparentSeparation (initial : Nat) (unit : Nat) (payment : Nat) : sequence «rav-zera» initial unit payment → (separated initial payment ↔ initial<unit) := by
  unfold sequence separated at *
  grind

theorem renewalDefeatsGap (initial : Nat) (unit : Nat) (payment : Nat) : sequence «rav-zera» initial unit payment → separated initial payment → ¬recurring initial unit payment := by
  unfold sequence separated recurring
  intro h hsep hrec
  specialize hrec unit
  grind

end Talmud.RepeatedWarningsChallenge
