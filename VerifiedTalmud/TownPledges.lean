import VerifiedTalmud.Catalog

namespace Talmud.TownPledges
open Catalog

/- SOURCE: Jerusalem Megillah 3:2:1–3.
MODELING: Separate two arguments. For the sale, compare a change of
owner category with loss of headcount. For a pledge by visitors
distinguish an individual from a town acting collectively. -/

def loss (sage : Person) (fromPublic toPublic : Prop) :=
  sage = «rabbi-meir» ∧ fromPublic ∧ ¬ toPublic

theorem headcountFails (large small : Nat) (h : small < large) :
    ¬ (loss «rabbi-meir» True True ↔ small < large) := by
  intro e
  exact (e.mpr h).2.2 trivial

theorem numericalOverreach (n m : Nat) (hn : 1 < n) :
    (m < n ∧ ¬ loss «rabbi-meir» (1 < n) (1 < m)) ↔ 1 < m ∧ m < n := by
  simp [loss,hn,and_comm]

def mandate (accepted : Option Bool) (threshold n : Nat) :=
  match accepted with
  | some true => 1 ≤ n
  | some false => False
  | none => threshold ≤ n

theorem distinguish (a : Option Bool) (n : Nat) :
    (mandate a 3 n ∧ ¬ mandate a 7 n) ↔ a = none ∧ 3 ≤ n ∧ n < 7 := by
  cases a with
  | none => simp [mandate]
  | some b => cases b <;> simp [mandate] <;> omega

def payAtPledge (judge visitor : Person) (collective : Prop) :=
  judge = «rabbi-ammi» ∧ visitor = «rabbi-helbo» ∧ ¬ collective

theorem locationInsufficient :
    ¬ ∃ fixed : Prop, ∀ group : Prop,
      fixed ↔ payAtPledge «rabbi-ammi» «rabbi-helbo» group := by
  rintro ⟨_,h⟩
  exact ((h True).mp ((h False).mpr ⟨rfl,rfl,id⟩)).2.2 trivial

end Talmud.TownPledges
