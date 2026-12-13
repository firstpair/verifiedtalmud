import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 82a:2. Geviha of Bei Katil explicitly gives the ten-condition account to Joshua ben Levi. Yohanan's tree condition is raised at 82a:1.
MODEL: Compare the union of a ten-element list and one proposed condition with the exact count. The text distinguishes authorities rather than requiring their agreement.
SOURCE: 82a:6–7. The earlier weekly schedule is distinct from Ezra's subsequent change of readers and verse count.
MODEL: Sunday is day zero. Compare the weekly reading dates independently of the number of verses.
-/
namespace Talmud.StipulationCount
open Catalog

def countReport (report author subject : Person) (n : Nat) :=
  report = «rav-geviha-of-bei-katil» ∧ author = «rabbi-yehoshua-b-levi» ∧
  subject = «joshua» ∧ n = 10

def treeTotal (v : Person) (base overlap : Nat) :=
  if v = «rabbi-yochanan-b-napacha» then base + 1 - overlap else base

theorem overlap (n k : Nat) (h : countReport «rav-geviha-of-bei-katil» «rabbi-yehoshua-b-levi» «joshua» n) :
    countReport «rav-geviha-of-bei-katil» «rabbi-yehoshua-b-levi» «joshua»
      (treeTotal «rabbi-yochanan-b-napacha» n k) ↔ k = 1 := by
  simp [countReport,treeTotal] at *
  omega

theorem distinct (n : Nat) (h : countReport «rav-geviha-of-bei-katil» «rabbi-yehoshua-b-levi» «joshua» n) :
    n < treeTotal «rabbi-yochanan-b-napacha» n 0 ∧ treeTotal «rabbi-yochanan-b-napacha» n 0 = 11 := by
  simp [countReport,treeTotal] at *
  omega

def revised (v : Person) (readers verses : Nat) := v = «ezra» ∧ readers = 3 ∧ verses = 10

theorem change (r v old : Nat) (h : revised «ezra» r v) (k : old = 1 ∨ old = 3) :
    v - 3 = 7 ∧ (r - old = 0 ↔ old = 3) := by
  unfold revised at h
  omega

def readingDay (n : Nat) := n % 7 = 6 ∨ n % 7 = 1 ∨ n % 7 = 4

theorem noGap (n : Nat) : readingDay n ∨ readingDay (n+1) ∨ readingDay (n+2) := by
  unfold readingDay
  omega

theorem twoTooFew (a b : Nat) (ordered : a < b) (_last : b < 7) :
    a + 4 ≤ b ∨ b + 4 ≤ a + 7 := by
  omega

theorem verseLoad (a b c : Nat) (h : revised «ezra» 3 (a+b+c)) :
    (4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c) ∧ (a ≠ b ∨ b ≠ c) := by
  unfold revised at h
  omega

end Talmud.StipulationCount
