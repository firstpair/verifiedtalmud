import VerifiedTalmud.Catalog
/-! 10b:1–2. The first flag records saying the Name first; the second that the words are for an offering. The verse says “an offering to the Lord” in that order. If the Name may not precede the word offering, where the speaker meant to mention it for an offering, all the more so it may not be mentioned in vain. -/
namespace Talmud.NamingTheLordBeforeTheOffering
open Catalog

def paragraph1 : List String := ["מניין", "שלא", "יאמר", "אדם", "לה'", "עולה", "לה'", "מנחה", "לה'", "תודה", "לה'", "שלמים", "תלמוד", "לומר", "קרבן", "לה'"]
def paragraph2 : List String := ["וקל", "וחומר", "ומה", "זה", "שלא", "נתכוון", "אלא", "להזכיר", "שם", "שמים", "על", "הקרבן", "אמרה", "תורה", "קרבן", "לה'", "לבטלה", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden (nameFirst forOffering : Bool) := nameFirst || !forOffering

theorem textualCase (o : Bool) :
    ((words.drop 0).take 4 = ["מניין", "שלא", "יאמר", "אדם"]) ∧
    (forbidden true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (n : Bool) :
    ((words.drop 16).take 6 = ["וקל", "וחומר", "ומה", "זה", "שלא", "נתכוון"]) ∧
    (forbidden n false = true ∧ forbidden false true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NamingTheLordBeforeTheOffering
