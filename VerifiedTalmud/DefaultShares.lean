import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 4:1:7. Yose reports Eleazar's default equal division against Zeira's proportional division. The alternative defense appeals to express agreement. The nearby example uses stakes of 50 and 150.
MODEL: two investors at the example's one-to-three ratio. Use quarter units of profit to avoid divisibility assumptions.
-/
namespace Talmud.DefaultShares
open Catalog

def alloc (v : Person) (express : Prop) (profit small large : Nat) :=
  ((v = «rav-zera» ∨ v = «rabbi-elazar-b-pedat» ∧ express) ∧
    small=profit ∧ large=3*profit) ∨
  (v = «rabbi-elazar-b-pedat» ∧ ¬express ∧ small=2*profit ∧ large=2*profit)

theorem shift (p a b c d : Nat) (s : Prop)
    (h : alloc «rabbi-elazar-b-pedat» s p a b)
    (k : alloc «rav-zera» s p c d) :
    a+b=4*p ∧ c+d=4*p ∧ a-c=d-b ∧ (a>c ↔ ¬s ∧ p>0) := by
  simp [alloc,«rav-zera»,«rabbi-elazar-b-pedat»] at *
  grind

theorem forceContract (p a b : Nat) (s : Prop) (pos : 0<p)
    (h : alloc «rabbi-elazar-b-pedat» s p a b) :
    alloc «rav-zera» s p a b ↔ s := by
  simp [alloc,«rav-zera»,«rabbi-elazar-b-pedat»] at *
  grind

theorem wholeUnits (p a b : Nat) (s : Prop)
    (h : alloc «rav-zera» s p a b) :
    (a%4=0 ∧ b%4=0) ↔ p%4=0 := by
  simp [alloc,«rav-zera»,«rabbi-elazar-b-pedat»] at *
  omega

end Talmud.DefaultShares
