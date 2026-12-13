import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 18:1:3. Rabbi Zeira’s question on the cup measure is answered by the explicit total for four Passover cups.
MODEL: Take the Italic quartarius to be q equal subunits. Assume the same amount of undiluted wine in all four portions when deriving an individual measure.
-/
namespace Talmud.ItalianCupDivision
open Catalog

def test (v : Person) (q x : Nat) := v=«rav-zera» ∧ (4*x=q)

theorem criterion (q x : Nat) (h : test «rav-zera» q x) :
    q%4=0 ∧ q/4=x ∧ 2*x+2*x=q := by
  simp [test] at * <;> omega

theorem boundary (q x y : Nat) (h : test «rav-zera» q x) (k : y<x) :
    4*y<q ∧ 4*(x+1)>q := by
  simp [test] at * <;> omega

end Talmud.ItalianCupDivision
