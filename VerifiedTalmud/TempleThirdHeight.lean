import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 5b:8-9. The proportion of the cherubim to Solomon’s Temple is transferred to a sixty-handbreadth tabernacle.
MODEL: Take ten of thirty as one third, and consider the stated ten-handbreadth ark and cover on this reading alone.
-/
namespace Talmud.TempleThirdHeight
open Catalog

def test (v : Person) (h a r : Nat) := v=«king-solomon» ∧ (h=3*(a+r))

theorem criterion (a r : Nat) :
    test «king-solomon» 60 a r ↔ a+r=20 := by
  simp [test] at * <;> grind

theorem boundary (a r : Nat) (h : test «king-solomon» 60 a r) :
    (r=10 ↔ a=10) ∧ (10<r ↔ a<10) := by
  simp [test] at * <;> grind

end Talmud.TempleThirdHeight
