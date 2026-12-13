import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:7:2. Yohanan’s ruling on the second claim is restricted to a claim lodged before the marriage.
MODEL: First claimant already known. Compare strict event order with distinct times and no other evidence.
-/
namespace Talmud.RivalArrival
open Catalog

def displaces (v : Person) (rival marriage : Nat) :=
  v=«rabbi-yochanan-b-napacha» ∧ rival<marriage

theorem postponement (r m k : Nat) :
    (¬displaces «rabbi-yochanan-b-napacha» r m ∧
       displaces «rabbi-yochanan-b-napacha» r (m+k)) ↔ m≤r ∧ r<m+k := by
  simp [displaces]

theorem noEndState (f : Nat → Prop) :
    ¬ ∀ r m : Nat, r≠m → (displaces «rabbi-yochanan-b-napacha» r m ↔ f (max r m)) := by
  intro h
  have a := h 1 2 (by decide)
  have b := h 2 1 (by decide)
  simp [displaces] at a b
  exact b a

theorem simultaneousShift (r m k : Nat) :
    displaces «rabbi-yochanan-b-napacha» (r+k) (m+k) ↔
    displaces «rabbi-yochanan-b-napacha» r m := by
  simp [displaces]

end Talmud.RivalArrival
