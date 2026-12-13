import VerifiedTalmud.Catalog

namespace Talmud.WheatFloors
open Catalog

/- SOURCE: Jerusalem Peah 2:4:1–3. The case raised by Simeon of Mitzpah
and Rabban Gamliel, Nahum the scribe's tradition, and the change of plan
with half of each wheat harvested. Abin asks if we could have known.
MODELING: Count peah obligations, not sheaves or amounts. Neither generic
species rule is assumed to decide two varieties of wheat. We prove what
the two outer rows alone leave logically open. -/

inductive Crop where | single | wheatPair | distinct deriving DecidableEq
abbrev Rule := Crop → Bool → Nat

def outer (r : Rule) := ∀ separate, r .single separate = 1 ∧ r .distinct separate = 2

def tradition (inquirer witness : Person) (r : Rule) :=
  inquirer = «rebbi-simeon-from-mitzpeh» ∧ witness = «nahum-the-scribe» ∧
  r .wheatPair false = 1 ∧ r .wheatPair true = 2

def schedule (joint splitCount : Nat) : Rule
  | .single, _ => 1
  | .distinct, _ => 2
  | .wheatPair, true => splitCount
  | .wheatPair, false => joint

theorem freeMiddle (x y : Nat) :
    outer (schedule x y) ∧
      (tradition «rebbi-simeon-from-mitzpeh» «nahum-the-scribe» (schedule x y) ↔ x = 1 ∧ y = 2) := by
  simp [outer, schedule, tradition]

theorem twoPlausibleFailures :
    ∃ r s, outer r ∧ outer s ∧ r .wheatPair false = 1 ∧ s .wheatPair true = 2 ∧
      ¬ tradition «rebbi-simeon-from-mitzpeh» «nahum-the-scribe» r ∧
      ¬ tradition «rebbi-simeon-from-mitzpeh» «nahum-the-scribe» s := by
  refine ⟨schedule 1 1, schedule 2 2, ?_⟩
  simp [outer, schedule, tradition]

theorem determined (r : Rule) (h : outer r)
    (t : tradition «rebbi-simeon-from-mitzpeh» «nahum-the-scribe» r) : r = schedule 1 2 := by
  funext c b
  cases c with
  | single => exact (h b).1
  | distinct => exact (h b).2
  | wheatPair => cases b; exact t.2.2.1; exact t.2.2.2

theorem diagnostic (r : Rule) (h : outer r)
    (t : tradition «rebbi-simeon-from-mitzpeh» «nahum-the-scribe» r) (c : Crop) :
    r c false ≠ r c true ↔ c = .wheatPair := by
  rw [determined r h t]
  cases c <;> decide

-- Matched portions only (early for early or late for late).
def mayCover (initial finalSplit : Bool) :=
  initial = true ∧ finalSplit = false

theorem revisedPlan (r : Rule) (t : tradition «rebbi-simeon-from-mitzpeh» «nahum-the-scribe» r)
    (i f : Bool) (change : i ≠ f) :
    mayCover i f ↔ r .wheatPair f < r .wheatPair i := by
  obtain ⟨_,_,hj,hs⟩ := t
  cases i <;> cases f <;> simp_all [mayCover]

end Talmud.WheatFloors
