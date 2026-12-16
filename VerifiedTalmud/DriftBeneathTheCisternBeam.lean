import VerifiedTalmud.Catalog
/-! 86b:1–2. Model the far side as strictly beyond the beam, starting at its near edge. A drift exactly equal to the width still does not pass the far edge. Use integer handbreadths. A smaller width cannot guarantee exclusion from this bound alone, since the maximal allowed drift would pass it. -/
namespace Talmud.DriftBeneathTheCisternBeam
open Catalog

def paragraph1 : List String := ["קורה", "ארבעה", "מתרת", "במים"]
def paragraph2 : List String := ["הא", "קא", "אזיל", "דלי", "לאידך", "גיסא", "ומייתי", "קים", "להו", "לרבנן", "דאין", "דלי", "מהלך", "יותר", "מארבעה", "טפחים"]

def words : List String := paragraph1 ++ paragraph2
abbrev crosses168 (width drift : Nat) := width < drift

theorem textualCase (d : Nat) :
    ((words.drop 0).take 4 = ["קורה", "ארבעה", "מתרת", "במים"] ∧
     (words.drop 14).take 6 = ["דאין", "דלי", "מהלך", "יותר", "מארבעה", "טפחים"]) ∧
    (d ≤ 4 → ¬ crosses168 4 d) := by
  refine ⟨by decide, ?_⟩
  unfold crosses168
  omega

theorem consequence (w : Nat) :
    ((words.drop 4).take 7 = ["הא", "קא", "אזיל", "דלי", "לאידך", "גיסא", "ומייתי"] ∧
     (words.drop 11).take 9 = ["קים", "להו", "לרבנן", "דאין", "דלי", "מהלך", "יותר", "מארבעה", "טפחים"]) ∧
    ((∀ d, d ≤ 4 → ¬ crosses168 w d) ↔ 4 ≤ w) := by
  refine ⟨by decide, ?_⟩
  unfold crosses168
  constructor
  · intro h
    have := h 4 (by decide)
    omega
  · intro h d hd
    omega

end Talmud.DriftBeneathTheCisternBeam
