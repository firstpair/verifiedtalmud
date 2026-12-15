import VerifiedTalmud.Catalog
/-! 7b:4–5. Compare removal of one barrier with the proposed extension. Leave the application to levirate marriage open. Hold the new impurity and subsequent immersion fixed. Test the cited exception for the eighth day coinciding with Passover eve. -/
namespace Talmud.AnAdditionalBarrierOnPassoverEve
open Catalog

def paragraph4 : List String := ["מי", "דמי", "התם", "חד", "איסורא", "הכא", "תרי", "איסורי", "מהו", "דתימא", "הואיל", "ואישתרי", "אישתרי"]
def paragraph5 : List String := ["ומנא", "תימרא", "דאמרינן", "הואיל", "ואישתרי", "אישתרי", "דתניא", "מצורע", "שחל", "שמיני", "שלו", "בערב", "הפסח", "וראה", "קרי", "בו", "ביום", "וטבל", "אמרו", "חכמים", "אע\"פ", "שאין", "טבול", "יום", "אחר", "נכנס", "זה", "נכנס"]

def words : List String := paragraph4 ++ paragraph5
abbrev remaining (barriers : Nat) (extendsToAll : Bool) := if extendsToAll then 0 else barriers - 1
abbrev exceptionalEntry (eighthDay eve immersed : Bool) := eighthDay && eve && immersed

theorem textualCase  :
    ((words.drop 2).take 6 = ["התם", "חד", "איסורא", "הכא", "תרי", "איסורי"] ∧
     (words.drop 10).take 3 = ["הואיל", "ואישתרי", "אישתרי"]) ∧
    (remaining 1 false = 0 ∧ remaining 2 false = 1 ∧ remaining 2 true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d e : Bool) :
    ((words.drop 20).take 11 = ["מצורע", "שחל", "שמיני", "שלו", "בערב", "הפסח", "וראה", "קרי", "בו", "ביום", "וטבל"] ∧
     (words.drop 33).take 8 = ["אע\"פ", "שאין", "טבול", "יום", "אחר", "נכנס", "זה", "נכנס"]) ∧
    (exceptionalEntry d e true = true ↔ d = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

end Talmud.AnAdditionalBarrierOnPassoverEve
