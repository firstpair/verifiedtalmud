import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 18b:13. In the two-male one-female case Rabbi Tarfon gives the priest the better male while Rabbi Akiva is read as granting the lesser.
MODEL: Use the English reading of משמנין, with values sorted x ≤ y. Track values alone, leaving the animal choice on ties unspecified.
-/
namespace Talmud.EweValuationInterval
open Catalog

def test (v : Person) (x y p : Nat) := x≤y ∧ (v=«rabbi-tarfon» ∧ p=y ∨ v=«rabbi-akiva» ∧ p=x)

theorem criterion (x y p q : Nat) (h : test «rabbi-tarfon» x y p) (k : test «rabbi-akiva» x y q) :
    p+q=x+y ∧ p-q=y-x := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

theorem boundary (x y p : Nat) (h : test «rabbi-tarfon» x y p) :
    test «rabbi-akiva» x y p ↔ 2*p=x+y := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

end Talmud.EweValuationInterval
