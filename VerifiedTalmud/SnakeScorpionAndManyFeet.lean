import VerifiedTalmud.Catalog
/-! 67b:14. Codes: 1 the snake (belly), 2 the scorpion (all fours), 3 the remaining class, “many feet”. Three: the snake (belly), the scorpion (all fours) and the centipede (many feet); each phrase present adds one. -/
namespace Talmud.SnakeScorpionAndManyFeet
open Catalog

def words : List String := ["ת\"ר", "(ויקרא", "יא,", "מב)", "הולך", "על", "גחון", "זה", "נחש", "כל", "לרבות", "השילשול", "ואת", "הדומה", "לשילשול", "על", "ארבע", "זה", "עקרב", "כל", "הולך", "לרבות", "את", "החיפושית", "ואת", "הדומה", "לחיפושית", "מרבה", "רגלים", "זה", "נדל", "עד", "כל", "לרבות", "את", "הדומה", "ואת", "הדומה", "לדומה"]

abbrev creature (belly fours : Bool) : Nat := if belly then 1 else if fours then 2 else 3
abbrev classes (belly fours many : Bool) : Nat := (if belly then 1 else 0) + (if fours then 1 else 0) + (if many then 1 else 0)

theorem textualCase  :
    ((words.drop 4).take 5 = ["הולך", "על", "גחון", "זה", "נחש"]) ∧
    (creature true false = 1 ∧ creature false true = 2 ∧ creature false false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["על", "ארבע", "זה", "עקרב"]) ∧
    (classes true true true = 3 ∧ classes true true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SnakeScorpionAndManyFeet
