import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 1:1:11. Rabbi Jeremiah treats the decorations as subordinate for seven days and subsequently prepared.
MODEL: Count from day one. Compare with the further holiday restriction under the other account, limited to its own duration, without assigning that account to a namesake.
-/
namespace Talmud.SukkahDecorationRelease
open Catalog

def test (v : Person) (h : Prop) (d e : Nat) := v=«rabbi-yirmeyah» ∧ (7<d+e ∧ (h → 8<d+e))

theorem criterion (d e : Nat) :
    test «rabbi-yirmeyah» False d e ∧ ¬test «rabbi-yirmeyah» True d e ↔ d+e=8 := by
  simp [test] at * <;> grind

theorem boundary (d e : Nat) (q : ¬test «rabbi-yirmeyah» False d e) :
    test «rabbi-yirmeyah» True d (e+2) ↔ d+e=7 := by
  simp [test] at * <;> grind

end Talmud.SukkahDecorationRelease
