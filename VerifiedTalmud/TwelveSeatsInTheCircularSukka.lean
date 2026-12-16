import VerifiedTalmud.Catalog
/-! 7b:21. Use the passage’s approximate three-to-one ratio in cubits and one cubit per person. Four cubits of diameter correspond to twelve places. The objection compares the twelve predicted places with Rabbi Yoḥanan’s twenty-four. Twice the modeled circumference would already correspond to twice the diameter. -/
namespace Talmud.TwelveSeatsInTheCircularSukka
open Catalog

def words : List String := ["מכדי", "גברא", "באמתא", "יתיב", "כל", "שיש", "בהקיפו", "שלשה", "טפחים", "יש", "בו", "רוחב", "טפח", "בתריסר", "סגי"]

abbrev seats287 (diameter : Nat) := 3 * diameter

theorem textualCase (d : Nat) :
    ((words.drop 1).take 3 = ["גברא", "באמתא", "יתיב"] ∧
     (words.drop 4).take 9 = ["כל", "שיש", "בהקיפו", "שלשה", "טפחים", "יש", "בו", "רוחב", "טפח"]) ∧
    (seats287 d = 12 ↔ d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold seats287
  omega

theorem consequence (d : Nat) :
    ((words.drop 13).take 2 = ["בתריסר", "סגי"]) ∧
    (seats287 4 + 12 = 24 ∧ seats287 (2*d) = 2 * seats287 d) := by
  refine ⟨by decide, ?_⟩
  unfold seats287
  omega

end Talmud.TwelveSeatsInTheCircularSukka
