import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 4:6:4. Rabbi Yudan excludes eight cubits exactly but admits any excess.
MODEL: Compare a strict clearance to the inclusive alternative in fixed positive subdivisions of a cubit.
-/
namespace Talmud.EighthCubitStrictness
open Catalog

def test (v : Person) (unit distance : Nat) := v=«rabbi-yudan» ∧ 0<unit ∧ 8*unit<distance

theorem criterion (u d : Nat) (h : 0<u) :
    8*u≤d ∧ ¬test «rabbi-yudan» u d ↔ d=8*u := by
  simp [test] at * <;> grind

theorem boundary (u d k : Nat) (h : 0<u) (p : d≤8*u) :
    test «rabbi-yudan» u (d+k) ↔ 8*u-d<k := by
  simp [test] at * <;> grind

end Talmud.EighthCubitStrictness
