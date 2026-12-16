import VerifiedTalmud.Catalog
/-! 111a:6. Represent the strength of a conclusion by a numerical bound. The dayyo rule leaves proposals no stronger than their source unchanged. Apply the source limit twice. The second application preserves the first result and the result remains bounded by the source. -/
namespace Talmud.TheSourceAsALimitOnInference
open Catalog

def words : List String := ["אלא", "דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]

abbrev capped151 (source proposal : Nat) := min source proposal

theorem textualCase (s p : Nat) :
    ((words.drop 1).take 6 = ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]) ∧
    (capped151 s p = p ↔ p ≤ s) := by
  refine ⟨by decide, ?_⟩
  unfold capped151; omega

theorem consequence (s p : Nat) :
    ((words.drop 2).take 5 = ["לבא", "מן", "הדין", "להיות", "כנדון"]) ∧
    (capped151 s (capped151 s p) = capped151 s p ∧ capped151 s p ≤ s) := by
  refine ⟨by decide, ?_⟩
  unfold capped151; omega

end Talmud.TheSourceAsALimitOnInference
