import VerifiedTalmud.Catalog
/-! 111b:11. Examine the structure of Rav Yosef’s list as a historical text. -/
namespace Talmud.ThreeWarnings
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "הני", "תלת", "מילי", "יהיב", "ארבונא", "לנהורא", "מן", "דסריק", "רישיה", "יבש", "ומן", "דשתי", "טיף", "טיף", "ומן", "דסיים", "מסני", "אדמייתניה", "כרעא"]

def warnings (p : Person) := if p = «rav-yosef-b-chiyya» then (words.drop 9).splitOn "ומן" else []
theorem count : words[4]? = some "תלת" ∧ (warnings «rav-yosef-b-chiyya»).length = 3 := by decide
theorem contrast : (warnings «rav-yosef-b-chiyya»).map List.getLast? = [some "יבש",some "טיף",some "כרעא"] ∧
    (warnings «rav-yosef-b-chiyya»)[1]? = some ["דשתי","טיף","טיף"] := by decide

end Talmud.ThreeWarnings
