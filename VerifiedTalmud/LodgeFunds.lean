import VerifiedTalmud.Catalog

namespace Talmud.LodgeFunds
open Catalog

/- SOURCE: Jerusalem Shekalim 4:2:3. Giddul bar Benjamin
reports the funding of two judges in the name of Assi. Shmuel
and Rav Huna assign the curtain weavers to different accounts.
MODELING: variable pay, no transfer between accounts. All other
fixed expenses have already been subtracted from both balances. -/
structure Payroll where
  first : Nat
  second : Nat
  weavers : Nat

def judges (x : Payroll) := x.first + x.second

def funded (reporter authority : Person) (x : Payroll) (lodge repair : Nat) :=
  reporter = «giddul-b-benjamin» ∧
    ((authority = «shmuel-(amora)» ∧ judges x + x.weavers ≤ lodge) ∨
     (authority = «rav-huna» ∧ judges x ≤ lodge ∧ x.weavers ≤ repair))

theorem robust (x : Payroll) (l r : Nat) :
    (funded «giddul-b-benjamin» «shmuel-(amora)» x l r ∧
      funded «giddul-b-benjamin» «rav-huna» x l r) ↔
    judges x + x.weavers ≤ l ∧ x.weavers ≤ r := by
  have ne : «shmuel-(amora)» ≠ «rav-huna» := by decide
  simp [funded,ne,Ne.symm ne]
  omega

theorem any_assignment (x : Payroll) (l r : Nat) :
    (funded «giddul-b-benjamin» «shmuel-(amora)» x l r ∨
      funded «giddul-b-benjamin» «rav-huna» x l r) ↔
    judges x ≤ l ∧ x.weavers ≤ max (l - judges x) r := by
  have ne : «shmuel-(amora)» ≠ «rav-huna» := by decide
  simp [funded,ne,Ne.symm ne]
  omega

theorem balanced_total (x : Payroll) (l r : Nat) (h : x.weavers > 0)
    (total : l+r = judges x + x.weavers) :
    (funded «giddul-b-benjamin» «shmuel-(amora)» x l r ↔ r = 0) ∧
    (funded «giddul-b-benjamin» «rav-huna» x l r ↔ r = x.weavers) ∧
    ¬ (funded «giddul-b-benjamin» «shmuel-(amora)» x l r ∧
      funded «giddul-b-benjamin» «rav-huna» x l r) := by
  have ne : «shmuel-(amora)» ≠ «rav-huna» := by decide
  simp [funded,ne,Ne.symm ne]
  omega

theorem sufficient_total_neither (x : Payroll) (h : 2 ≤ x.weavers) :
    ∃ l r, l+r = judges x + x.weavers ∧ judges x ≤ l ∧
      ¬ funded «giddul-b-benjamin» «shmuel-(amora)» x l r ∧
      ¬ funded «giddul-b-benjamin» «rav-huna» x l r := by
  refine ⟨judges x+1,x.weavers-1,?_⟩
  simp [funded]
  omega

/- SOURCE: 4:2:1,3. Compare only the designated source for
service vessels. Keep chamber disbursement surplus distinct
from libation surplus. No claims about use of the rest. -/
inductive Fund where | disbursementSurplus | libationSurplus
  deriving DecidableEq
open Fund

def utensils (p : Person) (f : Fund) :=
  ((p = «rabbi-yishmael-b-elisha» ∨ p = «rabbi-hanina-segan-hakohanim») ∧
    f = disbursementSurplus) ∨
  ((p = Person.akiva ∨ p = «rebbi-jehudah-dried-figs») ∧ f = libationSurplus)

theorem parallel (f : Fund) :
    (utensils «rebbi-jehudah-dried-figs» f ↔ utensils Person.akiva f) ∧
    (utensils «rebbi-jehudah-dried-figs» f ↔ ¬ utensils «rabbi-yishmael-b-elisha» f) ∧
    (utensils «rabbi-hanina-segan-hakohanim» f ↔ utensils «rabbi-yishmael-b-elisha» f) := by
  cases f <;> unfold utensils <;> decide

theorem source_test (p : Person) :
    (∃ f, utensils p f ∧ utensils «rebbi-jehudah-dried-figs» f) ↔
      p = Person.akiva ∨ p = «rebbi-jehudah-dried-figs» := by
  have h (f : Fund) : utensils «rebbi-jehudah-dried-figs» f ↔ f = libationSurplus := by
    cases f <;> unfold utensils <;> decide
  simp [h]
  simp [utensils]

end Talmud.LodgeFunds
