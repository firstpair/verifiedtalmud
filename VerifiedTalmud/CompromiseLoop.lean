import VerifiedTalmud.Catalog

namespace Talmud.CompromiseLoop
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 10:6:1–2.
MODELING: Model the three-step recovery cycle in the Mishnah by positions zero for buyer, one for second wife and two for first wife, before a compromise. The Gemara's creditor settlement qualifications are separate. -/

def compromiseLoop (rounds : Nat) (steps : Nat) (moves : Nat) := steps<3 ∧ moves=3*rounds+steps

theorem criterion (rounds : Nat) (steps : Nat) (moves : Nat) (h : compromiseLoop rounds steps moves) : moves/3=rounds := by
  unfold compromiseLoop at *
  grind

theorem consequence (rounds : Nat) (steps : Nat) (moves : Nat) (h : compromiseLoop rounds steps moves) : moves=3*rounds ↔ steps=0 := by
  unfold compromiseLoop at *
  grind

/- SOURCE: Jerusalem Talmud Ketubot 10:6:2.
MODELING: Test the settlement attributed to Yirmeyah with the senior creditor under the suggested additional-creditor qualifications. No claim that these conditions exhaust the cases. -/

def seniorSettlement (p : Person) (heir : Prop) (creditor : Prop) (afterAcquired : Prop) (exclusive : Prop) := p=«rabbi-yirmeyah» ∧ (heir ∨ (creditor ∧ (¬afterAcquired ∨ exclusive)))

theorem seniorSettlementCase (heir : Prop) (creditor : Prop) (afterAcquired : Prop) (exclusive : Prop) : seniorSettlement «rabbi-yirmeyah» heir creditor afterAcquired exclusive ∧ ¬heir ↔ ¬heir ∧ creditor ∧ (¬afterAcquired ∨ exclusive) := by
  unfold seniorSettlement at *
  grind

theorem seniorSettlementResult (heir : Prop) (creditor : Prop) (afterAcquired : Prop) : seniorSettlement «rabbi-yirmeyah» heir creditor afterAcquired True ∧ ¬seniorSettlement «rabbi-yirmeyah» heir creditor afterAcquired False ↔ ¬heir ∧ creditor ∧ afterAcquired := by
  unfold seniorSettlement at *
  grind

end Talmud.CompromiseLoop
