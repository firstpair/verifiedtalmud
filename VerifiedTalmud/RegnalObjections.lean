import VerifiedTalmud.Catalog

namespace Talmud.RegnalObjections
open Catalog
set_option autoImplicit false

def count (p : Person) (nisan : Prop) [Decidable nisan] (early later : Nat) :=
  p = «rav-yosef-b-chiyya» ∧ early = (if nisan then 2 else 3) ∧ later = (if nisan then 8 else 7)

theorem impossible (n : Prop) [Decidable n] :
    ¬count «rav-yosef-b-chiyya» n 2 7 := by
  by_cases h : n <;> simp [count,h]

theorem reversal (n m : Prop) [Decidable n] [Decidable m] :
    (∃ x y, count «rav-yosef-b-chiyya» n 2 x ∧ count «rav-yosef-b-chiyya» m y 7) ↔ n ∧ ¬m := by
  by_cases h : n <;> by_cases k : m <;> simp [count,h,k]

end Talmud.RegnalObjections
