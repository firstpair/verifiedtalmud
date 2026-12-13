import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 86a:4-5. Rav Naḥman transmits a distinction according to whether the owner’s stored object may be moved on Shabbat.
MODEL: Assume a tenant omitted from the eruv. Generalize one fixed object as sufficient for retained use. Count all stored objects and those movable.
-/
namespace Talmud.StoredObjectControl
open Catalog

def test (v : Person) (items movable : Nat) := v=«rav-nachman-b-yaakov» ∧ movable<items

theorem criterion (i m j n : Nat) (h : m≤i) (k : n≤j) :
    test «rav-nachman-b-yaakov» (i+j) (m+n) ↔ test «rav-nachman-b-yaakov» i m ∨ test «rav-nachman-b-yaakov» j n := by
  simp [test] at * <;> grind

theorem boundary (i m k : Nat) :
    test «rav-nachman-b-yaakov» (i+k) (m+k) ↔ test «rav-nachman-b-yaakov» i m := by
  simp [test] at * <;> grind

end Talmud.StoredObjectControl
