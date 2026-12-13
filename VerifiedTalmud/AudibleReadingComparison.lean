import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 15a:25. Rav Mattana uses Rabbi Yose’s ruling on an inaudible Shema to identify the view on reading.
MODEL: Compare after-the-fact validity for otherwise satisfactory recitations. Extend the cited contrast by assuming ordinary audible recitations succeed under both readings.
-/
namespace Talmud.AudibleReadingComparison
open Catalog

def test (v : Person) (h : Prop) := v=«rabbi-yose-b-chalafta» ∧ h ∨ v=«rabbi-yehudah-b-ilai»

theorem criterion (h : Prop) :
    test «rabbi-yehudah-b-ilai» h ∧ ¬test «rabbi-yose-b-chalafta» h ↔ ¬h := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (h k : Prop) :
    ((test «rabbi-yose-b-chalafta» h ↔ test «rabbi-yose-b-chalafta» k) ∧ (test «rabbi-yehudah-b-ilai» h ↔ test «rabbi-yehudah-b-ilai» k)) ↔ (h ↔ k) := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.AudibleReadingComparison
