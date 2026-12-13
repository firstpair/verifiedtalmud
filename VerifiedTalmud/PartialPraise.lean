import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 18b:13. Jeremiah ben Eleazar's contrast in the two descriptions of Noah.
MODEL: Count distinct commendations, treating partial as positive and strictly less than the total.
-/
namespace Talmud.PartialPraise
open Catalog

def partialPraise (v : Person) (k n : Nat) :=
  v = «rebbi-jeremiah-b-eleazar» ∧ 0 < k ∧ k < n

theorem feasible (n : Nat) :
    (∃ k, partialPraise «rebbi-jeremiah-b-eleazar» k n) ↔ 2 ≤ n := by
  simp [partialPraise]
  constructor
  · rintro ⟨k,h,l⟩; omega
  · intro h; exact ⟨1, by omega, by omega⟩

theorem noahPair (k : Nat) :
    partialPraise «rebbi-jeremiah-b-eleazar» k 2 ↔ k = 1 := by
  simp [partialPraise]; omega

end Talmud.PartialPraise
