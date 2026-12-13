import VerifiedTalmud.Catalog
import VerifiedTalmud.Garment

/-!
Jerusalem Bava Metzia 1:1:1–5 and Bavli Bava Metzia 3a:14.
Distinguish an ordinary oath on the disputed balance from the
institutional oath on a jointly held garment. The garment example
can only force an analogy if the oath has the requisite source.
-/
namespace Talmud.DisputedOath
open Catalog

inductive Basis | admission | witnesses | possession deriving DecidableEq
open Basis

def ordinary (p : Person) (b : Basis) : Prop :=
  b = admission ∨ p = «rabbi-chiyya»

def required (p : Person) (b : Basis) :=
  ordinary p b ∨ b = possession

def supported (p : Person) := p = «rabbi-chiyya» ∨ p = «rabbi-yochanan-b-napacha»

theorem exact_difference (b : Basis) :
    (required «rabbi-chiyya» b ∧ ¬ required «rabbi-yochanan-b-napacha» b) ↔
      b = witnesses := by
  cases b <;> simp [required,ordinary,show «rabbi-yochanan-b-napacha» ≠ «rabbi-chiyya» by decide]

theorem observe_garment :
    required «rabbi-chiyya» possession ∧ required «rabbi-yochanan-b-napacha» possession ∧
    ordinary «rabbi-chiyya» possession ∧ ¬ ordinary «rabbi-yochanan-b-napacha» possession := by
  simp [required,ordinary,show «rabbi-yochanan-b-napacha» ≠ «rabbi-chiyya» by decide]

theorem extra_premise (p : Person) :
    (required p possession → ordinary p possession) ↔ required p witnesses := by
  simp [ordinary,required]

theorem identify (p : Person) (h : supported p) :
    required p witnesses ↔ p = «rabbi-chiyya» := by
  rcases h with rfl | rfl <;> simp [required,ordinary]

/-- Assume exactly a positive part of a claim was independently proved,
    the defendant denied all, and all other prerequisites are met.
    The numerical generalization concerns the balance only. -/
def swornBalance (p : Person) (claim proved : Nat) :=
  if p = «rabbi-chiyya» then claim - proved else 0

theorem positive_balance (p : Person) (claim proved : Nat) (partialProof : proved < claim) :
    0 < swornBalance p claim proved ↔ required p witnesses := by
  simp [swornBalance,required,ordinary]
  split <;> simp_all <;> omega

theorem balance_preserved (claim proved : Nat) (partialProof : proved < claim) :
    proved + swornBalance «rabbi-chiyya» claim proved = claim ∧
    0 < swornBalance «rabbi-chiyya» claim proved := by
  simp [swornBalance]
  omega

theorem half_case (claim proved : Nat) (positive : 0 < proved) :
    (swornBalance «rabbi-chiyya» claim proved = proved ∧
     swornBalance «rabbi-yochanan-b-napacha» claim proved = 0) ↔ claim = 2 * proved := by
  simp [swornBalance,show «rabbi-yochanan-b-napacha» ≠ «rabbi-chiyya» by decide]
  omega

theorem fifty_zuz :
    swornBalance «rabbi-chiyya» 100 50 = 50 ∧
    swornBalance «rabbi-yochanan-b-napacha» 100 50 = 0 := by decide

/- Jerusalem 1:1:5 gives the sworn minima for claims to half and a
   third. The garment division theorem requires coverage. It cannot
   determine an allocation in the new case. Use twelfths. -/
theorem uncovered (k : Nat) (h : 0 < k) :
    ¬ BavaMetzia.Garment.Covered (12*k) (6*k) (4*k) := by
  intro c
  have := c.covers
  omega

theorem two_minima (k x y : Nat) :
    (2*x = 6*k ∧ 2*y = 4*k) ↔ x = 3*k ∧ y = 2*k := by omega

theorem unresolved_amount (k x y : Nat) (hx : 2*x = 6*k) (hy : 2*y = 4*k) :
    12*k - (x+y) = 7*k ∧ 12*k - (6*k + 4*k) = 2*k := by omega
end Talmud.DisputedOath
