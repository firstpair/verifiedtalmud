import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 5:3:1. Rabbi Eliezer permits sowing in a vineyard vat ten deep and four wide while the Sages forbid.
MODEL: Treat the dimensions as independent minima in handbreadths for the stated vat case alone.
-/
namespace Talmud.VineyardVatDimensions
open Catalog

def test (v : Person) (d w : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (10≤d ∧ 4≤w)

theorem criterion (d w k : Nat) :
    test «rabbi-eliezer-b-hyrcanus» (d+k) (w+k) ↔ max (10-d) (4-w)≤k := by
  simp [test] at * <;> omega

theorem boundary (d w : Nat) (h : d+w≤14) :
    test «rabbi-eliezer-b-hyrcanus» d w ↔ d=10 ∧ w=4 := by
  simp [test] at * <;> grind

end Talmud.VineyardVatDimensions
