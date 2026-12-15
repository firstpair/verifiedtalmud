import VerifiedTalmud.Catalog
/-! 86b:29–30. The flags mark that both bills are given to each wife and that one of them was lost. Both are given to each woman. Then the other is void too, since neither woman can receive both. -/
namespace Talmud.TwoIdenticalBillsMixedUp
open Catalog

def paragraph29 : List String := ["מתני׳", "שנים", "ששלחו", "שני", "גיטין", "שוין", "ונתערבו", "נותן", "שניהם", "לזו", "ושניהם", "לזו", "לפיכך", "אבד", "אחד", "מהן", "הרי", "השני", "בטל"]
def paragraph30 : List String := ["חמשה", "שכתבו", "כלל", "בתוך", "הגט", "איש", "פלוני", "מגרש", "פלונית", "ופלוני", "פלונית", "והעדים", "מלמטה", "כולן", "כשרין", "וינתן", "לכל", "אחת", "ואחת"]

def words : List String := paragraph29 ++ paragraph30
abbrev valid (bothGiven otherLost : Bool) : Bool := bothGiven && !otherLost

theorem textualCase  :
    ((words.drop 7).take 5 = ["נותן", "שניהם", "לזו", "ושניהם", "לזו"]) ∧
    (valid true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 12).take 7 = ["לפיכך", "אבד", "אחד", "מהן", "הרי", "השני", "בטל"]) ∧
    (valid b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoIdenticalBillsMixedUp
