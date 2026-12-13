import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 4:4:9. Patroki reports a comparison by appearance. Abbin explains the name by origin.
MODEL: Treat resemblance and origin as independent explanatory evidence. Do not assume either is a test of authenticity or that the accounts contradict.
-/
namespace Talmud.MufazDescriptions
open Catalog

def test (v : Person) (resemblance origin explained : Prop) := v=«rebbi-patroki-the-brother-of-rebbi-drosa» ∧ (explained ↔ resemblance ∨ origin)

theorem criterion (r o e : Prop) (h : test «rebbi-patroki-the-brother-of-rebbi-drosa» r o e) (k : e) :
    (r ↔ ¬o) ↔ ¬(r ∧ o) := by
  simp [test] at * <;> grind

theorem boundary (r e : Prop) :
    test «rebbi-patroki-the-brother-of-rebbi-drosa» r True e ∧ test «rebbi-patroki-the-brother-of-rebbi-drosa» r False e ↔ r ∧ e := by
  simp [test] at * <;> grind

end Talmud.MufazDescriptions
