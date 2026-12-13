import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 172a:4-7. Rava refuses both splitting a hundred into two fifties and merging two fifties.
MODEL: Record whether a live instrument is partly paid. Scale the equal halves and pay one note first. Other reasons for refusal are outside this comparison.
-/
namespace Talmud.PartialNoteBurden
open Catalog

def partPaid (v : Person) (splitNotes : Bool) (h p : Nat) :=
  v=«rava» ∧ 0<p ∧ p<2*h ∧ (splitNotes=true → p≠h)

theorem critical (n p : Nat) :
    partPaid «rava» false n p ∧ ¬partPaid «rava» true n p ↔ p=n ∧ 0<n := by
  simp [partPaid]; omega

theorem symmetry (n p : Nat) (s : Bool) :
    partPaid «rava» s n p ↔ partPaid «rava» s n (2*n-p) := by
  cases s <;> simp [partPaid] <;> omega

end Talmud.PartialNoteBurden
