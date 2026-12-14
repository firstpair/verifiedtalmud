import VerifiedTalmud.Catalog
/-! 63b:3–4. Double the principal; the principal of ten is illustrative. Only the principal. -/
namespace Talmud.DoubleOnlyForAClaimOfTheftUnderOath
open Catalog

def paragraph3 : List String := ["היכן", "פקדוני", "אמר", "לו", "נגנב", "משביעך", "אני", "ואמר", "אמן", "והעדים", "מעידים", "אותו", "שגנבו", "משלם", "תשלומי", "כפל", "הודה", "מעצמו", "משלם", "קרן", "וחומש", "ואשם"]
def paragraph4 : List String := ["קתני", "מיהא", "בטוען", "טענת", "גנב", "דמשלם", "תשלומי", "כפל", "אבל", "בטוען", "טענת", "אבד", "לא", "משלם", "תשלומי", "כפל", "ואפי'", "טוען", "טענת", "גנב", "בשבועה", "הוא", "דמשלם", "תשלומי", "כפל", "אבל", "שלא", "בשבועה", "אינו", "משלם", "תשלומי", "כפל"]

def words : List String := paragraph3 ++ paragraph4
abbrev payment (claimStolen sworn : Bool) (principal : Nat) : Nat := if claimStolen && sworn then 2 * principal else principal

theorem textualCase  :
    ((words.drop 9).take 7 = ["והעדים", "מעידים", "אותו", "שגנבו", "משלם", "תשלומי", "כפל"]) ∧
    (payment true true 10 = 20) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 47).take 7 = ["אבל", "שלא", "בשבועה", "אינו", "משלם", "תשלומי", "כפל"]) ∧
    (payment true false 10 = 10 ∧ payment false true 10 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubleOnlyForAClaimOfTheftUnderOath
