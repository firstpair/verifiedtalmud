import VerifiedTalmud.Catalog
/-! 41b:1. Use a common size scale for the opening and threshold in the ordinary household wooden utensils of 41a. Assume no other damage. The opening falls short precisely below the pomegranate threshold. -/
namespace Talmud.PomegranateOpeningThreshold
open Catalog

def words : List String := ["שיעורן", "כרמונים"]

abbrev loses550 (opening measure : Nat) := measure ≤ opening

theorem textualCase (p : Nat) :
    ((words.drop 0).take 2 = ["שיעורן", "כרמונים"]) ∧
    (loses550 p p) := by
  refine ⟨by decide, ?_⟩
  unfold loses550
  omega

theorem consequence (n p : Nat) :
    ((words.drop 0).take 2 = ["שיעורן", "כרמונים"]) ∧
    (¬ loses550 n p ↔ n < p) := by
  refine ⟨by decide, ?_⟩
  unfold loses550
  omega

end Talmud.PomegranateOpeningThreshold
