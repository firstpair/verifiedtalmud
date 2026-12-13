import VerifiedTalmud.Catalog

namespace Talmud.ReceiptBalance
open Catalog
set_option autoImplicit false

def exampleTerms (p : Person) (face receipt : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ ((face = 200 ∧ receipt = 100) ∨ (face = 100 ∧ receipt = 50))

theorem net (f r : Nat) (h : exampleTerms «rabbi-yehudah-b-ilai» f r) :
    f-r = r ∧ f-r < f ∧ f = 2*r := by
  unfold exampleTerms at h
  omega

def later (reporter : Person) (entry consummation : Nat) (t : Nat) :=
  reporter = «rav-zera» ∧ entry ≤ t ∧ entry ≤ consummation

theorem timing_gap (e c t : Nat) (order : e ≤ c) :
    (later «rav-zera» e c t ∧ ¬ c ≤ t) ↔ e ≤ t ∧ t < c := by
  simp [later,order]

theorem can_distinguish (e c : Nat) (order : e ≤ c) :
    (∃ t, later «rav-zera» e c t ∧ t < c) ↔ e < c := by
  simp [later,order]
  constructor
  · rintro ⟨t,h1,h2⟩
    omega
  · exact fun h => ⟨e,Nat.le_refl _,h⟩

end Talmud.ReceiptBalance
