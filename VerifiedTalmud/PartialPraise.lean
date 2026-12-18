import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 18b:13. Jeremiah ben Eleazar's contrast in the two descriptions of Noah.
MODEL: Count distinct commendations, treating partial as positive and strictly less than the total.
-/
namespace Talmud.PartialPraise
open Catalog

def partialPraise (v : Person) (k n : Nat) :=
  v = «rebbi-jeremiah-b-eleazar» ∧ 0 < k ∧ k < n

def attribution14 : List String := ["כולו", "שלא", "בפניו", "דכתיב", "(בראשית", "ו,", "ט)", "נח", "איש", "צדיק", "תמים", "היה", "בדורותיו"]

def participant (p : Person) : Bool :=
  if p = «noah» then decide ((attribution14.drop 7).take 1 = ["נח"]) else
  false

theorem feasible (n : Nat) :
    (∃ k, partialPraise «rebbi-jeremiah-b-eleazar» k n) ↔ 2 ≤ n := by
  simp [partialPraise]
  constructor
  · rintro ⟨k,h,l⟩; omega
  · intro h; exact ⟨1, by omega, by omega⟩

theorem noahPair (k : Nat) :
    (participant «noah» = true) ∧
    (partialPraise «rebbi-jeremiah-b-eleazar» k 2 ↔ k = 1) := by
  refine ⟨by decide, ?_⟩
  simp [partialPraise]; omega

end Talmud.PartialPraise
