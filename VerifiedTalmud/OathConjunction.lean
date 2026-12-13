import VerifiedTalmud.Catalog
/-! Shevuot 36a:6–8. SOURCE: the conjunction test in the final answer.
MODEL: detect the formula only immediately after lemor in these citations.
A variant with prefixed vav is a hypothetical contrast. -/
namespace Talmud.OathConjunction
open Catalog

def firstWords : List String := ["לאמר", "ארור", "האיש"]
def secondWords : List String := ["לאמר", "ארור", "האיש"]

def cite (p : Person) (s : List String) :=
  (p = «joshua» ∧ s = firstWords) ∨ (p = «king-saul» ∧ s = secondWords)
def integrated (s : List String) := s = ["לאמר","ארור","האיש"]

theorem parallel : firstWords = secondWords := by decide
theorem actual : integrated firstWords := by unfold integrated; decide

theorem agreement (p : Person) (s : List String) (h : cite p s) : integrated s := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact actual
  · rw [←parallel]
    exact actual

theorem ambiguous (s : List String) : cite «joshua» s ↔ cite «king-saul» s := by
  simp [cite, parallel]; grind

theorem altered (p : Person) : ¬cite p ["לאמר","וארור","האיש"] :=
  fun h => (by decide : ["לאמר","וארור","האיש"] ≠ ["לאמר","ארור","האיש"]) (agreement _ _ h)

end Talmud.OathConjunction
