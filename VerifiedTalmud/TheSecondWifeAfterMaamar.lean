import VerifiedTalmud.Catalog
/-! 17a:11–12. The youngest brother was born after the first died. The co-wife shares the exemption. Coordinates indicate required ḥalitza and permitted levirate marriage. Betrothal alone leaves the second wife requiring ḥalitza. Neither case permits levirate marriage with her. -/
namespace Talmud.TheSecondWifeAfterMaamar
open Catalog

def paragraph11 : List String := ["מתני׳", "כיצד", "אשת", "אחיו", "שלא", "היה", "בעולמו", "שני", "אחים", "ומת", "אחד", "מהן", "ונולד", "להן", "אח", "ואח\"כ", "ייבם", "השני", "את", "אשת", "אחיו", "ומת", "הראשונה", "יוצאה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו", "והשניה", "משום", "צרתה"]
def paragraph12 : List String := ["עשה", "בה", "מאמר", "ומת", "שניה", "חולצת", "ולא", "מתייבמת:"]

def words : List String := paragraph11 ++ paragraph12
abbrev secondWife (completed : Bool) := (!completed,false)

theorem textualCase  :
    ((words.drop 22).take 11 = ["הראשונה", "יוצאה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו", "והשניה", "משום", "צרתה"]) ∧
    (secondWife true = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 33).take 8 = ["עשה", "בה", "מאמר", "ומת", "שניה", "חולצת", "ולא", "מתייבמת:"]) ∧
    ((secondWife c).1 = !c ∧ (secondWife c).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheSecondWifeAfterMaamar
