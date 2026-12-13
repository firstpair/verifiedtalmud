import VerifiedTalmud.Catalog

namespace Talmud.OriginalVolume
open Catalog
set_option autoImplicit false

def measure (p : Person) (f l n : Nat) := (p=«rabbah-b-nachmani» ∨ p=«rav-yosef-b-chiyya») ∧ f+l=n

theorem separate (f l n k : Nat) (x : measure «rabbah-b-nachmani» f l n) (a : k≤f) : measure «rav-yosef-b-chiyya» (f-k) (l+k) n := by
  have distinct : «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» := by decide
  unfold measure at *
  grind

theorem wet (f l n w : Nat) (x : measure «rav-yosef-b-chiyya» f l n) : (f+w=n ↔ w=l) ∧ (n<f+w ↔ l<w) := by
  have distinct : «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» := by decide
  unfold measure at *
  grind

end Talmud.OriginalVolume
