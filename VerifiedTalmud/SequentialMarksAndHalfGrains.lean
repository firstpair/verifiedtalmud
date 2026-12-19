import VerifiedTalmud.Catalog
/-! 8a:5–7. Apply the baraita’s replacement rule to the two possible effects. For either order the second mark determines the classification. Count in half-units. Impact is classified as a boil and heat as a burn. Only heat first and impact last allows combination with the earlier half-boil. The order remains a question. -/
namespace Talmud.SequentialMarksAndHalfGrains
open Catalog

def paragraph5 : List String := ["ותניא", "שחין", "ומכוה", "אם", "שחין", "קודם", "למכוה", "בטל", "מכוה", "את", "השחין", "ואם", "מכוה", "קודמת", "לשחין", "בטל", "שחין", "את", "המכוה"]
def paragraph6 : List String := ["והכא", "היכי", "דמי", "כגון", "דהוה", "ביה", "חצי", "גריס", "שחין", "מעיקרא", "וליבן", "שפוד", "והכה", "בו", "ונפק", "ביה", "חצי", "גריס", "אחר"]
def paragraph7 : List String := ["מאי", "חבטא", "קדים", "ואתי", "הבלא", "ומבטל", "ליה", "לחבטא", "והוה", "ליה", "שחין", "ומכוה", "ולא", "מצטרפין", "או", "דלמא", "הבלא", "קדים", "ואתי", "חבטא", "ומבטל", "ליה", "להבלא", "והוה", "ליה", "שחין", "ושחין", "ומצטרף"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
inductive Mark where
  | boil | burn
  deriving DecidableEq
def survives (first second : Mark) := if first = second then first else second
def combined (m : Mark) (old fresh : Nat) := if m = .boil then old + fresh else old

theorem textualCase (a b : Mark) :
    ((words.drop 3).take 8 = ["אם", "שחין", "קודם", "למכוה", "בטל", "מכוה", "את", "השחין"] ∧
     (words.drop 11).take 8 = ["ואם", "מכוה", "קודמת", "לשחין", "בטל", "שחין", "את", "המכוה"]) ∧
    (survives a b = b ∧ (survives a b ≠ survives b a ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    ((words.drop 25).take 4 = ["חצי", "גריס", "שחין", "מעיקרא"] ∧
     (words.drop 35).take 3 = ["חצי", "גריס", "אחר"] ∧
     (words.drop 39).take 2 = ["חבטא", "קדים"] ∧
     (words.drop 50).take 2 = ["ולא", "מצטרפין"] ∧
     (words.drop 54).take 2 = ["הבלא", "קדים"] ∧
     (words.drop 65).take 1 = ["ומצטרף"]) ∧
    (combined (survives .boil .burn) 1 1 < 2 ∧ combined (survives .burn .boil) 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SequentialMarksAndHalfGrains
