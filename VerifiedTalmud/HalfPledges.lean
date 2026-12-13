import VerifiedTalmud.Catalog

namespace Talmud.HalfPledges
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 2:6:1–2.
MODELING: Use half-units for both the nominal share of a full nazir and the separately discussed offering cost. Keep these two quantities distinct. Extend Yudan’s cost comparison linearly to n similar independent undertakings. -/

inductive Phrase where | head | obligation | unclear
open Phrase
def whole (p : Person) (x : Phrase) :=
  x = head ∨ (x = unclear ∧ p = «rabbi-meir»)
def nominal (p : Person) (n : Nat) :=
  if p = «rabbi-meir» then 2*n else n
def expense (p : Person) (n : Nat) :=
  if p = «rabbi-meir» then 2*n else 3*n

theorem reading (x : Phrase) :
    (whole «rabbi-meir» x ∧ ¬(x = head)) ↔ x = unclear := by
  cases x <;> simp [whole]

theorem inversion (n : Nat) :
    (nominal «rabbi-meir» n > n ∧ expense «rabbi-meir» n < 3*n)
      ↔ 0 < n := by
  simp [nominal,expense]
  <;> omega

theorem matchedDifference (n : Nat) :
    nominal «rabbi-meir» n - n = 3*n - expense «rabbi-meir» n ∧
    expense «rabbi-meir» (2*n) + 2*n = 6*n := by
  simp [nominal,expense]
  <;> omega

theorem equalCost (m n : Nat) :
    expense «rabbi-meir» m = 3*n ↔ ∃ k : Nat, m = 3*k ∧ n = 2*k := by
  simp only [expense,eq_self,ite_true]
  constructor
  · intro h
    exact ⟨n/2,by omega,by omega⟩
  · rintro ⟨_,_,_⟩
    omega

end Talmud.HalfPledges
