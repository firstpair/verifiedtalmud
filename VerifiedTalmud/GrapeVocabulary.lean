import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:2:1. Judah and Yose identify the outer and inner grape parts in opposite ways.
MODEL: Compare the two reported vocabularies on a sample of physical components, without resolving the quantity needed for liability.
-/
namespace Talmud.GrapeVocabulary
open Catalog

def terms (v : Person) (skins seeds : Nat) :=
  if v = «rabbi-yehudah-b-ilai» then (skins,seeds) else (seeds,skins)

theorem identifies (s p : Nat) :
    terms «rabbi-yehudah-b-ilai» s p = terms «rabbi-yose-b-chalafta» s p ↔ s=p := by
  simp [terms, «rabbi-yehudah-b-ilai», «rabbi-yose-b-chalafta»]
  omega

theorem total (s p : Nat) (v : Person) :
    (terms v s p).1 + (terms v s p).2 = s+p := by
  unfold terms; split <;> simp [Nat.add_comm]

theorem imbalance (s p k : Nat) :
    ((terms «rabbi-yehudah-b-ilai» s p).1 ≥ k ∧ (terms «rabbi-yose-b-chalafta» s p).1 ≥ k)
    ↔ k ≤ min s p := by
  simp [terms, «rabbi-yehudah-b-ilai», «rabbi-yose-b-chalafta»]
  omega

end Talmud.GrapeVocabulary
