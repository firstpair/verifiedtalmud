import VerifiedTalmud.Catalog
/-! 56b:11–12. The first account substitutes gathering and praise for the two expressions in Ecclesiastes. The alternative account takes the discovery of hidden items as grounds for keeping the wording. -/
namespace Talmud.GatheredOrActuallyBuried
open Catalog

def paragraph11 : List String := ["מה", "עשה", "נטל", "את", "הפרוכת", "ועשאו", "כמין", "גרגותני", "והביא", "כל", "כלים", "שבמקדש", "והניחן", "בהן", "והושיבן", "בספינה", "לילך", "להשתבח", "בעירו", "שנאמר", "(קהלת", "ח,", "י)", "ובכן", "ראיתי", "רשעים", "קבורים", "ובאו", "וממקום", "קדוש", "יהלכו", "וישתכחו", "בעיר", "אשר", "כן", "עשו", "אל", "תיקרי", "קבורים", "אלא", "קבוצים", "אל", "תיקרי", "וישתכחו", "אלא", "וישתבחו"]
def paragraph12 : List String := ["איכא", "דאמרי", "קבורים", "ממש", "דאפילו", "מילי", "דמטמרן", "איגלייא", "להון"]

def words : List String := paragraph11 ++ paragraph12
abbrev interpretations419 (literal : Bool) := if literal then ("buried","revealed") else ("gathered","praised")

theorem textualCase  :
    ((words.drop 8).take 4 = ["והביא", "כל", "כלים", "שבמקדש"] ∧
     (words.drop 36).take 10 = ["אל", "תיקרי", "קבורים", "אלא", "קבוצים", "אל", "תיקרי", "וישתכחו", "אלא", "וישתבחו"]) ∧
    (interpretations419 false = ("gathered","praised")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    ((words.drop 46).take 9 = ["איכא", "דאמרי", "קבורים", "ממש", "דאפילו", "מילי", "דמטמרן", "איגלייא", "להון"]) ∧
    (interpretations419 l = ("buried","revealed") ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GatheredOrActuallyBuried
