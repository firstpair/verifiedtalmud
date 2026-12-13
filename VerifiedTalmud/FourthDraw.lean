import VerifiedTalmud.Catalog

namespace Talmud.FourthDraw
open Catalog

/- SOURCE: Yoma 26a:12–14.
MODELING: Three uncontested lotteries and two possible separate draws. Model Rava’s four-draw argument only. Leave the identity of Eliezer ben Yaakov unspecified. -/

def count (r : Person) (pan limbs : Nat) :=
  r = rava ∧ pan ≤ 1 ∧ limbs ≤ 1 ∧ 3 + pan + limbs = 4

theorem alternatives (a b : Nat) :
    count rava a b ↔ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  simp [count]
  <;> omega

def noPan (p : Person) (a : Nat) := p = «rabbi-yehudah-b-ilai» ∧ a = 0

theorem forced (a b : Nat) (h : count rava a b) :
    noPan «rabbi-yehudah-b-ilai» a ↔ b = 1 := by
  simp [count,noPan] at *
  <;> omega

theorem minimum (n a b : Nat) (h : n+a+b=4) (x : a=0) (y : b=0) : n=4 := by
  omega

end Talmud.FourthDraw
