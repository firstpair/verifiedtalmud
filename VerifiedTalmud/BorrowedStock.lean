import VerifiedTalmud.Catalog

namespace Talmud.BorrowedStock
open Catalog

/- SOURCE: Bava Metzia 75a:4–5.
MODELING: For a positive loan compare Huna’s matching stock rule with the reading of Isaac supported by Hiyya’s drops. Generalize to arbitrary positive whole units of a single commodity, abstracting from market conditions. -/

def permits (p : Person) (stock loan : Nat) :=
  0 < loan ∧ ((p = «rav-huna» ∧ loan ≤ stock) ∨
    (p = «rabbi-yitzhak» ∧ 0 < stock))

theorem gap (s n : Nat) :
    (permits «rabbi-yitzhak» s n ∧ ¬ permits «rav-huna» s n) ↔ 0 < s ∧ s < n := by
  have h : «rav-huna» ≠ «rabbi-yitzhak» := by decide
  simp [permits,h,Ne.symm h]
  <;> omega

theorem witness (s : Nat) :
    (∃ n, permits «rabbi-yitzhak» s n ∧ ¬ permits «rav-huna» s n) ↔ 0 < s := by
  simp only [gap]
  constructor
  · exact fun ⟨_,a,_⟩ => a
  · exact fun h => ⟨s+1,h,by omega⟩

theorem aggregate (s x y : Nat) (a : permits «rabbi-yitzhak» s x)
    (b : permits «rabbi-yitzhak» s y) :
    permits «rabbi-yitzhak» s (x+y) ∧
      (permits «rav-huna» s (x+y) ↔ x+y ≤ s) := by
  have h : «rav-huna» ≠ «rabbi-yitzhak» := by decide
  simp [permits,h,Ne.symm h] at *
  <;> omega

end Talmud.BorrowedStock
