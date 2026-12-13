import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 4:1:1,3. Yohanan's "one third" is read as a third of the
larger measure, as illustrated by eighteen against twelve. Test the
anonymous proposal to deduct a common allowance for cultivation.
MODELING: integer widths in cubits. A deduction must leave positive widths.
-/

namespace Talmud.VineyardClearing
open Catalog

def scales (speaker : Person) (large small deduction : Nat) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ deduction < small ∧ deduction < large ∧
  2*(large-deduction) = 3*(small-deduction)

theorem forcedDeduction (a b d : Nat) :
    scales «rabbi-yochanan-b-napacha» a b d ↔
      b < a ∧ d + 2*a = 3*b := by
  simp [scales]
  omega

theorem possible (a b : Nat) :
    (∃ d, scales «rabbi-yochanan-b-napacha» a b d) ↔
      b < a ∧ 2*a ≤ 3*b := by
  simp only [forcedDeduction]
  constructor
  · rintro ⟨d,h⟩
    omega
  · intro h
    exact ⟨3*b - 2*a,by omega,by omega⟩

theorem perimeter (d : Nat) :
    scales «rabbi-yochanan-b-napacha» 16 12 d ↔ d = 4 := by
  rw [forcedDeduction]
  omega

theorem noUniformAllowance :
    ¬∃ d, scales «rabbi-yochanan-b-napacha» 16 12 d ∧
      scales «rabbi-yochanan-b-napacha» 24 16 d := by
  rintro ⟨d,x,y⟩
  rw [perimeter] at x
  rw [forcedDeduction] at y
  omega

theorem commonCriterion (a b x y : Nat) (first : b < a) (second : y < x) :
    (∃ d, scales «rabbi-yochanan-b-napacha» a b d ∧
      scales «rabbi-yochanan-b-napacha» x y d) ↔
      2*a ≤ 3*b ∧ 3*b + 2*x = 3*y + 2*a := by
  simp only [forcedDeduction]
  constructor
  · rintro ⟨d,h,k⟩
    omega
  · intro h
    exact ⟨3*b-2*a, ⟨first,by omega⟩,second,by omega⟩

end Talmud.VineyardClearing
