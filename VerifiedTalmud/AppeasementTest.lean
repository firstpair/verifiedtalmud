import VerifiedTalmud.Catalog
/-! 21b:6. TEXT A counterfactual about ten people at the moment of the vow. -/
namespace Talmud.AppeasementTest
open Catalog

def words : List String := ["ההוא", "דאתא", "לקמיה", "דרבה", "בר", "רב", "הונא", "אמר", "ליה", "אילו", "היו", "עשרה", "בני", "אדם", "שיפייסוך", "באותה", "שעה", "מי", "נדרת", "אמר", "ליה", "לא", "והתירו"]

def question (p : Person) := p = «rabbah-b-rav-huna» ∧ (words.drop 3).take 4 = ["דרבה","בר","רב","הונא"]

theorem condition : question «rabbah-b-rav-huna» ∧ (words.drop 9).take 3 = ["אילו","היו","עשרה"] ∧
    (words.drop 15).take 2 = ["באותה","שעה"] := by unfold question; decide

theorem answer : question «rabbah-b-rav-huna» ∧ words.drop 17 = ["מי","נדרת","אמר","ליה","לא","והתירו"] := by
  unfold question; decide

end Talmud.AppeasementTest
