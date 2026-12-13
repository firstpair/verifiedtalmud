import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:3:14. Zeira’s qualification as transmitted by Jacob bar Aḥa requires enough daylight to put the tefillin back on.
MODEL: Measure the time before reuse and time to put them on in whole units. Equality means just enough time.
-/
namespace Talmud.LastTefillinOpportunity
open Catalog

def test (v : Person) (daylight wait dressing : Nat) := v=«rav-zera» ∧ wait+dressing≤daylight

theorem criterion (d w k a : Nat) (h : test «rav-zera» d w a) :
    test «rav-zera» d (w+k) a ↔ k≤d-w-a := by
  simp [test] at * <;> grind

theorem boundary (d w a k : Nat) :
    test «rav-zera» (d+k) (w+k) a ↔ test «rav-zera» d w a := by
  simp [test] at * <;> grind

end Talmud.LastTefillinOpportunity
