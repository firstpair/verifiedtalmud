import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 3a:11. Rav divides the night into three watches and relates a lament in each.
MODEL: Count one reported lament per watch over whole nights plus the completed watches of one unfinished night. No equal duration is assumed.
-/
namespace Talmud.WatchLamentCount
open Catalog

def test (v : Person) (n w e : Nat) := v=«rav» ∧ (w<3 ∧ e=3*n+w)

theorem criterion (n w e : Nat) (h : test «rav» n w e) :
    e/3=n ∧ e%3=w := by
  simp [test] at * <;> grind

theorem boundary (n w e : Nat) (h : test «rav» n w e) :
    (e+1)/3=n+1 ↔ w=2 := by
  simp [test] at * <;> grind

end Talmud.WatchLamentCount
