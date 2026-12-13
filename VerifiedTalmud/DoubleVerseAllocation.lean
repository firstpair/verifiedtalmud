import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 5:1:1. Rabbi allocates one occurrence to each relationship and Rabbi Akiva treats both prohibitions together.
MODEL: Count distinct assignments of the two textual occurrences and require both relationships to be covered. Do not infer separate evidentiary requirements.
-/
namespace Talmud.DoubleVerseAllocation
open Catalog

def test (v : Person) (h p : Nat) := (v=«rabi» ∨ v=«rabbi-akiva») ∧ h+p=2 ∧ 0<h ∧ 0<p

theorem criterion (h p : Nat) (q : test «rabi» h p) :
    h=1 ∧ p=1 ∧ test «rabbi-akiva» h p := by
  simp [test,«rabi»,«rabbi-akiva»] at * <;> grind

theorem boundary (h p : Nat) (q : h+p=2) :
    ¬test «rabbi-akiva» h p ↔ h=2 ∨ p=2 := by
  simp [test,«rabi»,«rabbi-akiva»] at * <;> grind

end Talmud.DoubleVerseAllocation
