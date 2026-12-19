import VerifiedTalmud.Catalog
/-! 29b:9–12. Not. The flag says whether spun; buy. -/
namespace Talmud.SuspectWoolBleached
open Catalog

def paragraph9 : List String := ["ואין", "לוקחין", "ממנו", "צמר", "מלובן", "וצואי:", "השתא", "צמר", "מלובן", "לא", "זבנינן", "צואי", "מיבעיא", "אלא", "חדא", "קתני", "צמר", "מלובן", "מצואתו:"]
def paragraph10 : List String := ["אבל", "לוקחין", "ממנו", "טוי", "ובגדים:", "השתא", "טוי", "זבנינן", "בגדים", "מיבעיא", "מאי", "בגדים", "נמטי:"]
def paragraph11 : List String := ["מתני׳", "החשוד", "על", "השביעית", "אין", "לוקחין", "ממנו", "פשתן", "ואפילו", "סרק", "אבל", "לוקחין", "מהם", "טוי", "ואריג:"]
def paragraph12 : List String := ["גמ׳", "השתא", "טוי", "זבנינן", "אריג", "מיבעיא", "מאי", "אריג", "תיכי:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev buy5256 (spun : Bool) : Bool := spun

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואין", "לוקחין", "ממנו", "צמר", "מלובן", "וצואי:"]) ∧
    (buy5256 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 5 = ["אבל", "לוקחין", "מהם", "טוי", "ואריג:"]) ∧
    (buy5256 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuspectWoolBleached
