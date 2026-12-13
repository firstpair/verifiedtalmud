import VerifiedTalmud.Catalog

namespace Talmud.AcquisitionSpace
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Gittin 8:3:1–9. Distinguish a find,
delivery directed by a creditor, and entry into roof airspace.
Distances use whole units of the relevant measure. -/

inductive FindTest where | distanceOnly | declared
  deriving DecidableEq

def respondent : FindTest → Option Person
  | .distanceOnly => none
  | .declared => some «rabbi-shimon-b-lakish»

/-- 8:3:5. For any number of earlier contenders, test whether
anyone established a PRIOR claim by the proposed four-cubit route.
No priority rule between successful claimants is assumed. -/
structure Crowd where
  present : Nat → Prop
  distance : Nat → Nat
  claimed : Nat → Prop

def prior (v : FindTest) (c : Crowd) : Prop :=
  ∃ i, c.present i ∧ c.distance i < 4 ∧ (v = .distanceOnly ∨ c.claimed i)

theorem missing_declaration (v : FindTest)
    (h : respondent v = some «rabbi-shimon-b-lakish») (c : Crowd) :
    (prior .distanceOnly c ∧ ¬ prior v c) ↔
    (∃ i, c.present i ∧ c.distance i < 4) ∧
    ∀ i, c.present i → c.distance i < 4 → ¬ c.claimed i := by
  cases v <;> simp [respondent,prior] at *

theorem two_contenders (v : FindTest)
    (h : respondent v = some «rabbi-shimon-b-lakish») (c : Crowd) (a b : Nat)
    (only : ∀ i, c.present i ↔ i = a ∨ i = b) (near : c.distance a < 4 ∧ c.distance b < 4) :
    ¬ prior v c ↔ ¬ c.claimed a ∧ ¬ c.claimed b := by
  cases v <;> simp [respondent,prior,only] at *
  grind

/-- 8:3:7. The objection contrasts outright waiver and instructed
delivery. Count the remaining burden in halves of the original debt. -/
inductive Instruction where | waive | deliver

def owes (instruction : Instruction) (toLender toBorrower : Nat) : Nat :=
  match instruction with
  | .waive => 0
  | .deliver => if toLender < toBorrower then 0 else if toBorrower < toLender then 2 else 1

theorem waiver_difference (l b : Nat) :
    owes .waive l b ≠ owes .deliver l b ↔ b ≤ l := by
  simp only [owes]
  (repeat' split) <;> omega

theorem reciprocal (l b : Nat) : owes .deliver l b + owes .deliver b l = 2 := by
  simp only [owes]
  (repeat' split) <;> omega

/-- 8:3:9. At a roof without a parapet, compare the stated
three-handbreadth measure with the Sabbath parallel. The two
distances need not be equal. Rest is a separate condition. -/
inductive Test where | roof | sabbath
  deriving DecidableEq

def proximitySource : Test → Person
  | .roof => «rabbi-elazar-b-pedat»
  | .sabbath => «rav-adda-b-achvah»

def proximityReporter : Test → Option Person
  | .roof => none
  | .sabbath => some «rebbi-abba-b-hamnuna»

def meets (test : Test) (top bottom : Nat) (rest : Bool) : Prop :=
  match test with
  | .roof => top < 3
  | .sabbath => bottom < 3 ∧ rest

theorem distinct_conditions (v : Test) (h : proximityReporter v = some «rebbi-abba-b-hamnuna»)
    (upper lower : Nat) (r : Bool) :
    (meets .roof upper lower r ∧ ¬ meets v upper lower r) ↔
    upper < 3 ∧ (3 ≤ lower ∨ r = false) := by
  cases v <;> simp [proximityReporter,meets] at *
  cases r <;> simp

theorem same_distance (v : Test) (h : proximitySource v = «rav-adda-b-achvah») (d : Nat) (r : Bool) :
    (¬ (meets .roof d d r ↔ meets v d d r)) ↔ d < 3 ∧ r = false := by
  cases v <;> simp [proximitySource,«rav-adda-b-achvah»,«rabbi-elazar-b-pedat»,meets] at *

/-- The parapet changes the reference height. The no-parapet
three-handbreadth convention is not added to the parapet. -/
def roofEntry (parapet : Option Nat) (height : Nat) := height < parapet.getD 3

theorem altered_roof (p : Nat) :
    (∀ h, roofEntry (some p) h ↔ roofEntry none h) ↔ p = 3 := by
  simp [roofEntry]
  constructor
  · intro e
    have ep := e p
    have en := e 3
    omega
  · intro e
    simp [e]

end Talmud.AcquisitionSpace
