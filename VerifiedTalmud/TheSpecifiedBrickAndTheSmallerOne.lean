import VerifiedTalmud.Catalog
/-! 3b:6–7. Use half-handbreadths as units. The explicitly specified full brick measures three handbreadths. Model coating as the total added width in the same units. Positive coating below full width leaves a strictly smaller core. -/
namespace Talmud.TheSpecifiedBrickAndTheSmallerOne
open Catalog

def paragraph6 : List String := ["ת\"ש", "הקורה", "שאמרו", "רחבה", "כדי", "לקבל", "אריח", "והאריח", "חצי", "לבינה", "של", "ג'", "טפחים"]
def paragraph7 : List String := ["התם", "ברברבתא", "דיקא", "נמי", "דקתני", "של", "שלשה", "טפחים", "מכלל", "דאיכא", "זוטרא", "ש\"מ:"]

def words : List String := paragraph6 ++ paragraph7
abbrev fullBrick : Nat := 6
abbrev smallBrick (coating : Nat) := fullBrick - coating

theorem textualCase  :
    ((words.drop 7).take 6 = ["והאריח", "חצי", "לבינה", "של", "ג'", "טפחים"]) ∧
    (fullBrick / 2 = 3 ∧ 2 * (fullBrick / 2) = fullBrick) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Nat) :
    ((words.drop 13).take 2 = ["התם", "ברברבתא"] ∧
     (words.drop 18).take 7 = ["של", "שלשה", "טפחים", "מכלל", "דאיכא", "זוטרא", "ש\"מ:"]) ∧
    (0 < c → c < fullBrick → smallBrick c < fullBrick ∧ smallBrick c + c = fullBrick) := by
  refine ⟨by decide, ?_⟩
  unfold smallBrick fullBrick
  omega

end Talmud.TheSpecifiedBrickAndTheSmallerOne
