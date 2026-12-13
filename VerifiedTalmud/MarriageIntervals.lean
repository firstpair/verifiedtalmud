import VerifiedTalmud.Catalog

namespace Talmud.MarriageIntervals
open Catalog

/- SOURCE: Jerusalem Yevamot 6:6:1,3. Ammi reports Resh Lakish's
reading of Abraham's ten years in Canaan. The following teaching also
excludes illness of either spouse or his absence overseas. Hanina
bar Agil reports a different cutoff for ketubah in the third marriage.
MODELING: Count disjoint whole years after the relevant starting event.
No partial years, diagnosis or practical advice. Years in the list
are independently marked for each exclusion, possibly overlapping.
The financial comparison considers only marriages one through five
in the passage and holds the stated childlessness condition fixed. -/

structure Year where
  away : Bool
  heIll : Bool
  sheIll : Bool

def excluded (y : Year) := y.away || y.heIll || y.sheIll

def eligible : List Year → Nat
  | [] => 0
  | y :: ys => (if excluded y then 0 else 1) + eligible ys

def skipped : List Year → Nat
  | [] => 0
  | y :: ys => (if excluded y then 1 else 0) + skipped ys

def reached (via source : Person) (ys : List Year) :=
  via = «rabbi-ammi» ∧ source = «rabbi-shimon-b-lakish» ∧ 10 ≤ eligible ys

theorem partition (ys : List Year) : eligible ys + skipped ys = ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases h : excluded y <;> simp [eligible,skipped,h] <;> omega

theorem calendar (ys : List Year) :
    reached «rabbi-ammi» «rabbi-shimon-b-lakish» ys ↔ 10 + skipped ys ≤ ys.length := by
  have := partition ys
  simp only [reached,eq_self,true_and]
  omega

theorem concatenate (xs ys : List Year) : eligible (xs ++ ys) = eligible xs + eligible ys := by
  induction xs with
  | nil => simp [eligible]
  | cons x xs ih => simp [eligible,ih,Nat.add_assoc]

theorem simultaneous (xs ys : List Year) (a b : Bool) :
    reached «rabbi-ammi» «rabbi-shimon-b-lakish» (xs ++ ⟨true,a,b⟩ :: ys) ↔
    reached «rabbi-ammi» «rabbi-shimon-b-lakish» (xs ++ ys) := by
  simp [reached,concatenate,eligible,excluded]

theorem oneYearMatters (xs ys : List Year) (y : Year) :
    (reached «rabbi-ammi» «rabbi-shimon-b-lakish» (xs ++ y :: ys) ∧
      ¬ reached «rabbi-ammi» «rabbi-shimon-b-lakish» (xs ++ ys)) ↔
    excluded y = false ∧ eligible xs + eligible ys = 9 := by
  cases h : excluded y <;> simp [reached,concatenate,eligible,h] <;> omega

theorem restart (before after : List Year) :
    (reached «rabbi-ammi» «rabbi-shimon-b-lakish» (before ++ after) ∧
      ¬ reached «rabbi-ammi» «rabbi-shimon-b-lakish» after) ↔
      eligible after < 10 ∧ 10 - eligible after ≤ eligible before := by
  simp only [reached,eq_self,true_and,concatenate]
  omega

-- Compare only the reported third-marriage correction. No independent
-- ruling on the other marriages is attributed to Hanina.
def firstScale (i : Nat) := 1 ≤ i ∧ i ≤ 3
def revised (via : Person) (i : Nat) :=
  via = «rebbi-hanina-b-agil» ∧ firstScale i ∧ i ≠ 3

theorem soleChange (i : Nat) (h : 1 ≤ i ∧ i ≤ 5) :
    (¬ (firstScale i ↔ revised «rebbi-hanina-b-agil» i)) ↔ i = 3 := by
  simp only [revised,firstScale,eq_self,true_and]
  omega

-- Accounting only: hypothetical amounts due in the five cases.
-- This does not assume actual payment or settle later recourse.
def ledger (p : Nat → Prop) (due credited : Nat → Nat) :=
  ∀ i, 1 ≤ i → i ≤ 5 →
    (p i → credited i = due i) ∧ (¬ p i → credited i = 0)

def total (f : Nat → Nat) := f 1 + f 2 + f 3 + f 4 + f 5

theorem aggregateDifference (due a b : Nat → Nat)
    (orig : ledger firstScale due a)
    (amend : ledger (revised «rebbi-hanina-b-agil») due b) :
    total a = total b + due 3 ∧ (total a = total b ↔ due 3 = 0) := by
  have entry (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 5) := And.intro (orig i lo hi) (amend i lo hi)
  have e₁ := entry 1 (by decide) (by decide)
  have e₂ := entry 2 (by decide) (by decide)
  have e₃ := entry 3 (by decide) (by decide)
  have e₄ := entry 4 (by decide) (by decide)
  have e₅ := entry 5 (by decide) (by decide)
  simp [revised,firstScale] at e₁ e₂ e₃ e₄ e₅
  unfold total
  omega

end Talmud.MarriageIntervals
