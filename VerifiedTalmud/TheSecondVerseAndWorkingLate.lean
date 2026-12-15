import VerifiedTalmud.Catalog
/-! 2b:9–10. Allow extended work as the proposed explanation of activity outside the day. Take the second verse to classify the contested work interval as day. The first observation alone allows an overtime explanation. -/
namespace Talmud.TheSecondVerseAndWorkingLate
open Catalog

def paragraph9 : List String := ["מאי", "ואומר"]
def paragraph10 : List String := ["וכי", "תימא", "מכי", "ערבא", "שמשא", "ליליא", "הוא", "ואינהו", "דמחשכי", "ומקדמי", "תא", "שמע", "והיו", "לנו", "הלילה", "משמר", "והיום", "מלאכה"]

def words : List String := paragraph9 ++ paragraph10
abbrev explainsWork (day overtime : Bool) := day || overtime
abbrev fitsBoth (day overtime : Bool) := explainsWork day overtime && day

theorem textualCase (o : Bool) :
    ((words.drop 0).take 2 = ["מאי", "ואומר"] ∧
     (words.drop 2).take 10 = ["וכי", "תימא", "מכי", "ערבא", "שמשא", "ליליא", "הוא", "ואינהו", "דמחשכי", "ומקדמי"]) ∧
    (explainsWork false o = o ∧ explainsWork true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d o : Bool) :
    ((words.drop 12).take 8 = ["תא", "שמע", "והיו", "לנו", "הלילה", "משמר", "והיום", "מלאכה"]) ∧
    (explainsWork d o ≠ fitsBoth d o ↔ d = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

end Talmud.TheSecondVerseAndWorkingLate
