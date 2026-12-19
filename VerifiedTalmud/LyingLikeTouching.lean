import VerifiedTalmud.Catalog
/-! 6a:1. Her own touch. Defiles clothes. -/
namespace Talmud.LyingLikeTouching
open Catalog

def words : List String := ["כמגע", "עצמה", "מה", "מגע", "עצמה", "מטמא", "אדם", "לטמא", "בגדים", "אף", "משכבה", "ומושבה", "מטמא", "אדם", "לטמא", "בגדים"]

abbrev clothes4523 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["כמגע", "עצמה"]) ∧
    (clothes4523 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["אף", "משכבה", "ומושבה", "מטמא", "אדם", "לטמא", "בגדים"]) ∧
    (clothes4523 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LyingLikeTouching
