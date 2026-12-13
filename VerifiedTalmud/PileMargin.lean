import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 9:4:2. Joshua ben Levi considers one set of expenses and Yose ben Hanina both. Judah's alternative in 9:4:1 is explained as the seed quantity.
MODEL: hold the baseline pile requirement fixed and compare the two expense additions in common crop units.
-/
namespace Talmud.PileMargin
open Catalog

def enough (v : Person) (yield pile a b : Nat) :=
  (v = «rabbi-yehoshua-b-levi» ∧ pile+a ≤ yield) ∨
  (v = «rabbi-yose-b-chanina» ∧ pile+a+b ≤ yield)

theorem window (y p a b : Nat) :
    (enough «rabbi-yehoshua-b-levi» y p a b ∧ ¬enough «rabbi-yose-b-chanina» y p a b) ↔
      p+a ≤ y ∧ y < p+a+b := by
  simp [enough,«rabbi-yehoshua-b-levi»,«rabbi-yose-b-chanina»]

theorem coincidence (p a b : Nat) :
    (∀ y, enough «rabbi-yehoshua-b-levi» y p a b ↔
      enough «rabbi-yose-b-chanina» y p a b) ↔ b=0 := by
  simp [enough,«rabbi-yehoshua-b-levi»,«rabbi-yose-b-chanina»]
  constructor
  · intro h
    have := h (p+a)
    omega
  · intro h y
    omega

def recovered (v : Person) (seed y : Nat) := v=«rabbi-abahu» ∧ seed≤y

theorem seedSeparates (p a b seed : Nat) :
    (∀ y, (enough «rabbi-yose-b-chanina» y p a b → recovered «rabbi-abahu» seed y) ∧
      (recovered «rabbi-abahu» seed y → enough «rabbi-yehoshua-b-levi» y p a b)) ↔
      p+a ≤ seed ∧ seed ≤ p+a+b := by
  simp [enough,recovered,«rabbi-yehoshua-b-levi»,«rabbi-yose-b-chanina»]
  constructor
  · intro h
    have := h seed
    have := h (p+a+b)
    omega
  · intro h y
    omega

end Talmud.PileMargin
