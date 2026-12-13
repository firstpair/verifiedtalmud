import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:5:8. Rabbi Abba limits Shmuel’s exemption from a separate study blessing after Shema to immediate study.
MODEL: Test eligibility for relying on Shema alone. Let s be its completion, t the start of study. Use discrete stages and compare the unqualified reading with the immediate reading.
-/
namespace Talmud.ImmediateStudyQualification
open Catalog

def test (v : Person) (s t : Nat) := v=«shmuel-(amora)» ∧ s≤t ∨ v=«rabbi-abba» ∧ s=t

theorem criterion (s t : Nat) :
    test «shmuel-(amora)» s t ∧ ¬test «rabbi-abba» s t ↔ s<t := by
  simp [test,«shmuel-(amora)»,«rabbi-abba»] at * <;> grind

theorem boundary (s t k : Nat) (h : test «shmuel-(amora)» s t) :
    test «rabbi-abba» (s+k) t ↔ k=t-s := by
  simp [test,«shmuel-(amora)»,«rabbi-abba»] at * <;> grind

end Talmud.ImmediateStudyQualification
