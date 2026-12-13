import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 26a:15. Rabbi Yoḥanan as transmitted by Rabbi Parnakh requires the palm spine to project a handbreadth above the myrtle.
MODEL: Measure from a common origin in subdivisions of the handbreadth.
-/
namespace Talmud.MyrtleProjection
open Catalog

def test (v : Person) (unit palm myrtle : Nat) := v=«rabbi-yochanan-b-napacha» ∧ myrtle+unit≤palm

theorem joint (u p a b : Nat) :
    test «rabbi-yochanan-b-napacha» u p (max a b) ↔ test «rabbi-yochanan-b-napacha» u p a ∧ test «rabbi-yochanan-b-napacha» u p b := by
  simp [test] at * <;> omega

theorem trim (u p m t : Nat) (h : u>0) :
    test «rabbi-yochanan-b-napacha» u (p-t) m ↔ test «rabbi-yochanan-b-napacha» u p (m+t) := by
  simp [test] at * <;> omega

end Talmud.MyrtleProjection
