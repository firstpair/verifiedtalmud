import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 1:5:1. Rabbi Yehuda gives distinct exceptions to the two acts of public exposure.
MODEL: Count omitted acts under the two stated conditions, without extending one condition to both.
-/
namespace Talmud.SeparateExceptions
open Catalog

def test (v : Person) (a b : Bool) := if v=«rabbi-yehudah-b-ilai» then a.toNat+b.toNat else 0

theorem single (a b : Bool) :
    test «rabbi-yehudah-b-ilai» a b=1 ↔ a≠b := by
  cases a <;> cases b <;> decide

theorem recover (a b c : Bool) :
    test «rabbi-yehudah-b-ilai» a b=test «rabbi-yehudah-b-ilai» a c ↔ b=c := by
  cases a <;> cases b <;> cases c <;> decide

end Talmud.SeparateExceptions
