import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 38a:11. Judah reports twenty-four rising to forty-eight, against twelve rising to twenty-four for the house of Avtinas.
MODEL: Count daily wages in maneh for a fixed mix of days on either side of the increase.
-/
namespace Talmud.IncenseWages
open Catalog

def pay (v : Option Person) (before after : Nat) :=
  if v=some «rabbi-yehudah-b-ilai» then 24*before+48*after else 12*before+24*after

theorem scale (a b : Nat) :
    pay (some «rabbi-yehudah-b-ilai») a b=2*pay none a b := by
  simp [pay]; omega

theorem cross (a b c d : Nat) (h : a+b=c+d) :
    pay (some «rabbi-yehudah-b-ilai») a b=pay none c d ↔ b=0 ∧ c=0 := by
  simp [pay]; omega

end Talmud.IncenseWages
