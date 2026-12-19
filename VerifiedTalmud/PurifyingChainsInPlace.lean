import VerifiedTalmud.Catalog
/-! 51b:9. The Mishnah speaks of a chain on the animal. Assume unobstructed access and consider only whether attachment itself requires removal. With the same access assumption neither named operation requires detachment. The model does not treat immersion alone as complete purification. -/
namespace Talmud.PurifyingChainsInPlace
open Catalog

def words : List String := ["ומזין", "עליהן", "וטובלן", "במקומן:"]

def context51bp8 : List String := ["וכל", "בעלי", "השיר", "יוצאין", "בשיר", "ונמשכין", "בשיר."]
inductive Act where
  | sprinkle | immerse
  deriving DecidableEq
def requiresRemoval (_act : Act) (obstructed : Bool) := obstructed

theorem textualCase  :
    ((words.drop 0).take 2 = ["ומזין", "עליהן"]) ∧
    ((context51bp8.drop 0).take 7 = ["וכל", "בעלי", "השיר", "יוצאין", "בשיר", "ונמשכין", "בשיר."] ∧ (requiresRemoval .sprinkle false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Act) :
    ((words.drop 2).take 2 = ["וטובלן", "במקומן:"]) ∧
    ((context51bp8.drop 0).take 7 = ["וכל", "בעלי", "השיר", "יוצאין", "בשיר", "ונמשכין", "בשיר."] ∧ (requiresRemoval a false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.PurifyingChainsInPlace
