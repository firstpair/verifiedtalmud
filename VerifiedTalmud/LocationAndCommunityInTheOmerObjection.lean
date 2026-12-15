import VerifiedTalmud.Catalog
/-! 36a:16–17. Track the supervision rationale alone. In the absence of a priest performing the act, location supplies the distinction. The reply treats communal responsibility as a further safeguard in this comparison. This is not a general permission for unsupervised work. -/
namespace Talmud.LocationAndCommunityInTheOmerObjection
open Catalog

def paragraph16 : List String := ["לישה", "נהי", "דבזריזין", "ליתא", "במקום", "זריזין", "איתא", "דאמר", "מר", "בלילה", "כשירה", "בזר", "חוץ", "לחומת", "עזרה", "פסולה", "לאפוקי", "לתיתה", "דאינה", "בזריזין", "ולא", "במקום", "זריזין"]
def paragraph17 : List String := ["ומאי", "שנא", "ממנחת", "העומר", "דתניא", "מנחת", "העומר", "לותתין", "אותה", "וצוברין", "אותה", "ציבור", "שאני"]

def words : List String := paragraph16 ++ paragraph17
abbrev supervised (priest courtyard : Bool) := priest || courtyard
abbrev safeguard (priest courtyard communal : Bool) := supervised priest courtyard || communal

theorem textualCase (c : Bool) :
    ((words.drop 9).take 7 = ["בלילה", "כשירה", "בזר", "חוץ", "לחומת", "עזרה", "פסולה"] ∧
     (words.drop 16).take 7 = ["לאפוקי", "לתיתה", "דאינה", "בזריזין", "ולא", "במקום", "זריזין"]) ∧
    (supervised false c ≠ supervised false false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    ((words.drop 28).take 8 = ["מנחת", "העומר", "לותתין", "אותה", "וצוברין", "אותה", "ציבור", "שאני"]) ∧
    (safeguard false false p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LocationAndCommunityInTheOmerObjection
