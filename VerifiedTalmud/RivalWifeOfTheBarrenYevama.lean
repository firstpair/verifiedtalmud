import VerifiedTalmud.Catalog
/-! 80b:14–15. The first flag marks that the levirate mitzva was in some way fulfilled, the second that the rival wife stands before him. In the first case the mitzva was not fulfilled at all, so she is penalized. Where the mitzva was in some way fulfilled and nothing else weighs against her, one might think she is not penalized; so both cases are needed. -/
namespace Talmud.RivalWifeOfTheBarrenYevama
open Catalog

def paragraph14 : List String := ["הכונס", "את", "יבמתו", "כו':", "וצריכא", "דאי", "אשמעינן", "בהך", "קמייתא", "משום", "דלא", "איקיים", "מצות", "יבום"]
def paragraph15 : List String := ["אבל", "הכא", "דאיקיים", "מצות", "יבום", "אימא", "לא"]

def words : List String := paragraph14 ++ paragraph15
abbrev penalize (mitzvaFulfilled beforeHim : Bool) : Bool := !mitzvaFulfilled || beforeHim

theorem textualCase  :
    ((words.drop 9).take 5 = ["משום", "דלא", "איקיים", "מצות", "יבום"]) ∧
    (penalize false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 7 = ["אבל", "הכא", "דאיקיים", "מצות", "יבום", "אימא", "לא"]) ∧
    (penalize true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RivalWifeOfTheBarrenYevama
