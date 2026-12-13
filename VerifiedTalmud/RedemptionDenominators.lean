import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 54a:3. Yoshiah computes the added fifth against the final payment and Yonatan against the principal.
MODEL: Equation in exact integral units. The Hebrew citation names Leviticus 27:15, while the English gives 27:27.
-/
namespace Talmud.RedemptionDenominators
open Catalog

def valid (v : Person) (principal addend : Nat) :=
  if v=«rabbi-yoshiah» then 5*addend=principal+addend else 5*addend=principal

theorem ratio (p a b : Nat) (h : valid «rabbi-yoshiah» p a) (k : valid «rabbi-yonatan» p b) :
    p=20*(a-b) ∧ 4*a=5*b := by
  simp [valid,«rabbi-yoshiah»,«rabbi-yonatan»] at *; omega

theorem integral (p : Nat) :
    (∃ a b, valid «rabbi-yoshiah» p a ∧ valid «rabbi-yonatan» p b) ↔ p%20=0 := by
  simp [valid,«rabbi-yoshiah»,«rabbi-yonatan»]; constructor
  · rintro ⟨a,b,h,k⟩; omega
  · intro _; exact ⟨⟨p/4,by omega⟩,⟨p/5,by omega⟩⟩

theorem twenty :
    valid «rabbi-yoshiah» 20 5 ∧ valid «rabbi-yonatan» 20 4 := by
  simp [valid,«rabbi-yoshiah»,«rabbi-yonatan»]

end Talmud.RedemptionDenominators
