import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 106b:11. Rabbi Akiva and Rabbi Hanina exchange uses of the collection surplus and libation surplus.
MODEL: Treat both funds as comparable amounts. Record altar and vessel allocations respectively, leaving the unrelated produce dispute aside.
-/
namespace Talmud.SurplusAccountSwitch
open Catalog

def test (v : Person) (c l a b : Nat) := (v=«rabbi-akiva» ∧ a=c ∧ b=l) ∨ (v=«rabbi-hanina-segan-hakohanim» ∧ a=l ∧ b=c)

theorem criterion (c l a b : Nat) (h : test «rabbi-akiva» c l a b) :
    (test «rabbi-hanina-segan-hakohanim» c l a b ↔ c=l) ∧ test «rabbi-hanina-segan-hakohanim» c l b a := by
  simp [test,«rabbi-akiva»,«rabbi-hanina-segan-hakohanim»] at * <;> grind

theorem boundary (c l a b x y : Nat) (h : test «rabbi-akiva» c l a b) (q : test «rabbi-hanina-segan-hakohanim» c l x y) :
    a+b=x+y ∧ a-x=y-b ∧ x-a=b-y := by
  simp [test,«rabbi-akiva»,«rabbi-hanina-segan-hakohanim»] at * <;> grind

end Talmud.SurplusAccountSwitch
