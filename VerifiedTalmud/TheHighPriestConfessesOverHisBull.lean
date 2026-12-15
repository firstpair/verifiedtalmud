import VerifiedTalmud.Catalog
/-! 35b:14–15. He stands east of the bull facing west and leans both his hands on it, then confesses; h is the number of hands laid on the bull. He names wrongs, rebellions and sins, three kinds, once in his confession and again in his plea for atonement; n is the number named each time. -/
namespace Talmud.TheHighPriestConfessesOverHisBull
open Catalog

def paragraph14 : List String := ["מתני׳", "בא", "לו", "אצל", "פרו", "ופרו", "היה", "עומד", "בין", "האולם", "ולמזבח", "ראשו", "לדרום", "ופניו", "למערב", "והכהן", "עומד", "במזרח", "ופניו", "למערב", "וסומך", "שתי", "ידיו", "עליו", "ומתודה"]
def paragraph15 : List String := ["וכך", "היה", "אומר", "אנא", "השם", "עויתי", "פשעתי", "חטאתי", "לפניך", "אני", "וביתי", "אנא", "השם", "כפר", "נא", "לעונות", "ולפשעים", "ולחטאים", "שעויתי", "ושפשעתי", "ושחטאתי", "לפניך", "אני", "וביתי", "ככתוב", "בתורת", "משה", "עבדך", "(ויקרא", "טז,", "ל)", "כי", "ביום", "הזה", "יכפר", "וגו'", "והן", "עונין", "אחריו", "ברוך", "שם", "כבוד", "מלכותו", "לעולם", "ועד"]

def words : List String := paragraph14 ++ paragraph15
abbrev hands : Nat := 2
abbrev sinKinds : Nat := 3

theorem textualCase (h : Nat) :
    ((words.drop 20).take 5 = ["וסומך", "שתי", "ידיו", "עליו", "ומתודה"]) ∧
    (h = hands → 1 < h) := by
  refine ⟨by decide, ?_⟩
  unfold hands
  omega

theorem consequence (n : Nat) :
    ((words.drop 30).take 6 = ["עויתי", "פשעתי", "חטאתי", "לפניך", "אני", "וביתי"]) ∧
    (n = sinKinds → n + n = 6) := by
  refine ⟨by decide, ?_⟩
  unfold sinKinds
  omega

end Talmud.TheHighPriestConfessesOverHisBull
