import VerifiedTalmud.Catalog
/-! 98a:20–21. Rabbi Yosei ben Kisma gives a conditional sign. The narrative reports that the water changed as specified. The reported sign satisfies the implication under either truth value of the prediction. The subsequent burial request is a separate report. -/
namespace Talmud.TheRequestedSignAtPamyas
open Catalog

def paragraph20 : List String := ["אמרו", "לו", "ואף", "על", "פי", "כן", "אמר", "להם", "אם", "כך", "יהפכו", "מי", "מערת", "פמייס", "לדם", "ונהפכו", "לדם"]
def paragraph21 : List String := ["בשעת", "פטירתו", "אמר", "להן", "העמיקו", "לי", "ארוני"]

def words : List String := paragraph20 ++ paragraph21
abbrev consistent359 (prediction sign : Bool) := !prediction || sign

theorem textualCase  :
    ((words.drop 6).take 11 = ["אמר", "להם", "אם", "כך", "יהפכו", "מי", "מערת", "פמייס", "לדם", "ונהפכו", "לדם"]) ∧
    (consistent359 true true = true ∧ consistent359 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 15).take 2 = ["ונהפכו", "לדם"]) ∧
    (consistent359 p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheRequestedSignAtPamyas
