import VerifiedTalmud.Catalog
/-! 41b:7–8. The flags say whether a mention is used to block the principle of dayo and whether one is used for the oath. Each is needed once, so both mentions are used. The flags say misappropriation is stated in the lower verse and in the upper one. The verbal analogy between the two teaches that the upper verse, too, speaks of an oath. -/
namespace Talmud.TwoMentionsOfMisappropriation
open Catalog

def paragraph7 : List String := ["ולמאן", "דאמר", "שליחות", "יד", "צריכה", "חסרון", "הני", "תרתי", "שליחות", "יד", "למה", "לי", "חדא", "שלא", "תאמר", "דיו", "לבא", "מן", "הדין", "להיות", "כנדון"]
def paragraph8 : List String := ["ואידך", "לכדתניא", "(שמות", "כב,", "ז)", "ונקרב", "בעל", "הבית", "אל", "האלהים", "לשבועה", "אתה", "אומר", "לשבועה", "או", "אינו", "אלא", "לדין", "נאמרה", "שליחות", "יד", "למטה", "ונאמרה", "שליחות", "יד", "למעלה", "מה", "להלן", "לשבועה", "אף", "כאן", "לשבועה"]

def words : List String := paragraph7 ++ paragraph8
abbrev mentionsUsed (dayo oath : Bool) : Nat := (if dayo then 1 else 0) + (if oath then 1 else 0)
abbrev forOath (above below : Bool) : Bool := above && below

theorem textualCase  :
    ((words.drop 6).take 10 = ["הני", "תרתי", "שליחות", "יד", "למה", "לי", "חדא", "שלא", "תאמר", "דיו"]) ∧
    (mentionsUsed true true = 2 ∧ mentionsUsed true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 39).take 8 = ["נאמרה", "שליחות", "יד", "למטה", "ונאמרה", "שליחות", "יד", "למעלה"]) ∧
    (forOath true b = b ∧ forOath false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoMentionsOfMisappropriation
