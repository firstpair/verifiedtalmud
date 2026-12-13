import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 17a:12. Eliezer and Yose bar Hanina describe a tilt of the scales.
MODEL: equal numerical adjustment to opposite sides of a balance.
The arithmetic is illustrative, not a measurement of divine judgment.
-/
namespace Talmud.MercyScales
open Catalog

def favored (v : Person) (merits sins shift : Nat) :=
  (v = «rabbi-eliezer-b-hyrcanus» ∧ merits + shift > sins) ∨
  (v = «rabbi-yose-b-chanina» ∧ merits > sins-shift)

theorem compare (m s k : Nat) :
    ¬(favored «rabbi-eliezer-b-hyrcanus» m s k ↔
      favored «rabbi-yose-b-chanina» m s k) ↔ m=0 ∧ s<k := by
  simp [favored,«rabbi-eliezer-b-hyrcanus»,«rabbi-yose-b-chanina»]
  omega

theorem balanced (n k : Nat) (h : 0<n) :
    (favored «rabbi-eliezer-b-hyrcanus» n n k ∧
      favored «rabbi-yose-b-chanina» n n k) ↔ 0<k := by
  simp [favored,«rabbi-eliezer-b-hyrcanus»,«rabbi-yose-b-chanina»]
  omega

def overlooks (teacher : Person) (m s finalCount : Nat) :=
  teacher = «rava» ∧ finalCount = if m < s-1 then s else s-1

theorem restored (m s n : Nat) (h : overlooks «rava» m s n) :
    n > m ↔ m+2 ≤ s := by
  unfold overlooks at h
  split at h <;> omega

end Talmud.MercyScales
