import VerifiedTalmud.Catalog
/-! 10b:17–19. Special marks the espoused maidservant. Compare the offering for unwitting conduct and lashes after warning as separate scenarios. In the ordinary case both parties are liable in each scenario. Count the man’s offerings in the grouping described by the aligned explanation. In the special case only completed acts count and repeated completions yield one offering. -/
namespace Talmud.OfferingAndLiabilityInTheTwoCases
open Catalog

def paragraph17 : List String := ["מתני׳", "מה", "בין", "שפחה", "לבין", "כל", "העריות", "שלא", "שוותה", "להן", "לא", "בעונש", "ולא", "בקרבן", "שכל", "העריות", "בחטאת", "ושפחה", "באשם", "כל", "העריות", "בנקבה", "ושפחה", "בזכר"]
def paragraph18 : List String := ["כל", "העריות", "אחד", "האיש", "ואחד", "האשה", "שוין", "במכות", "ובקרבן", "ובשפחה", "לא", "השוה", "לא", "האיש", "לאשה", "במכות", "ולא", "השוה", "אשה", "לאיש", "בקרבן"]
def paragraph19 : List String := ["כל", "העריות", "עשה", "בהן", "את", "המערה", "כגומר", "וחייב", "על", "כל", "ביאה", "וביאה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
inductive Offering1302 where
  | femaleSin | maleGuilt
  deriving DecidableEq
open Offering1302
abbrev kind1302 (special : Bool) := if special then maleGuilt else femaleSin
abbrev owes1302 (special man : Bool) := !special || man
abbrev lashes1302 (special man : Bool) := !special || !man
abbrev count1302 (special : Bool) (begunOnly complete : Nat) := if special then min 1 complete else begunOnly + complete

theorem textualCase (m : Bool) :
    ((words.drop 14).take 10 = ["שכל", "העריות", "בחטאת", "ושפחה", "באשם", "כל", "העריות", "בנקבה", "ושפחה", "בזכר"] ∧
     (words.drop 33).take 12 = ["ובשפחה", "לא", "השוה", "לא", "האיש", "לאשה", "במכות", "ולא", "השוה", "אשה", "לאיש", "בקרבן"]) ∧
    (kind1302 false = femaleSin ∧ kind1302 true = maleGuilt ∧ owes1302 false m = lashes1302 false m ∧ owes1302 true m ≠ lashes1302 true m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b c : Nat) :
    ((words.drop 47).take 10 = ["עשה", "בהן", "את", "המערה", "כגומר", "וחייב", "על", "כל", "ביאה", "וביאה"]) ∧
    (count1302 true b c < count1302 false b c ↔ 0 < b ∨ 1 < c) := by
  refine ⟨by decide, ?_⟩
  simp [count1302] <;> omega

end Talmud.OfferingAndLiabilityInTheTwoCases
