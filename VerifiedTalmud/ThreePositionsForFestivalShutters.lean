import VerifiedTalmud.Catalog
/-! 12a:1. Abaye distinguishes unhinged shutters and those with a side hinge. In this festival case the decree about a middle hinge leaves both endpoints unchanged. The stricter school extends the side-hinge prohibition to a central hinge. The other declines to do so. The full three-case comparison isolates the disputed position. -/
namespace Talmud.ThreePositionsForFestivalShutters
open Catalog

def words : List String := ["מר", "סבר", "גזרינן", "ציר", "באמצע", "אטו", "ציר", "מן", "הצד", "ומר", "סבר", "לא", "גזרינן:"]

def context11bp16 : List String := ["והתניא", "במה", "דברים", "אמורים", "בשאין", "להן", "ציר", "אבל", "יש", "להן", "ציר", "דברי", "הכל", "אסור", "אמר", "אביי", "בשיש", "להן", "ציר", "מן", "הצד", "דברי", "הכל", "אסור", "אין", "להן", "ציר", "כל", "עיקר", "דברי", "הכל", "מותר", "כי", "פליגי", "בשיש", "להן", "ציר", "באמצע"]
inductive Hinge where
  | none | center | side
  deriving DecidableEq
def forbidden (decree : Bool) : Hinge → Bool
  | .none => false
  | .center => decree
  | .side => true
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context11bp16.drop 14).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 7 = ["גזרינן", "ציר", "באמצע", "אטו", "ציר", "מן", "הצד"]) ∧
    (((context11bp16.drop 18).take 14 = ["ציר", "מן", "הצד", "דברי", "הכל", "אסור", "אין", "להן", "ציר", "כל", "עיקר", "דברי", "הכל", "מותר"]) ∧ (forbidden d .none = false ∧ forbidden d .side = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (h : Hinge) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 4 = ["ומר", "סבר", "לא", "גזרינן:"]) ∧
    (((context11bp16.drop 18).take 14 = ["ציר", "מן", "הצד", "דברי", "הכל", "אסור", "אין", "להן", "ציר", "כל", "עיקר", "דברי", "הכל", "מותר"]) ∧ (forbidden true h ≠ forbidden false h ↔ h = .center)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ThreePositionsForFestivalShutters
