import VerifiedTalmud.Catalog
/-! 34b:3, 34b:6. The proposed analogy from assembly would suggest inclusion in appearance. Under the default exemption being tested, an express exclusion matters exactly where that competing inference would apply. Model only the stated obstacle to extrapolation. Repeated sources such as matza and assembly block it if they are redundant. The response concerning phylacteries and appearance instead claims that each is needed. -/
namespace Talmud.WhyAppearanceNeedsASeparateExclusion
open Catalog

def paragraph3 : List String := ["איצטריך", "סד\"א", "נילף", "ראיה", "ראיה", "מהקהל"]
def paragraph6 : List String := ["ונילף", "מהקהל", "משום", "דהוה", "מצה", "והקהל", "שני", "כתובים", "הבאים", "כאחד", "וכל", "שני", "כתובים", "הבאין", "כאחד", "אין", "מלמדים"]
def context34bp2 : List String := ["והרי", "ראיה", "דמצות", "עשה", "שהזמן", "גרמא", "וטעמא", "דכתב", "רחמנא", "(שמות", "כג,", "יז)", "זכורך", "להוציא", "הנשים", "הא", "לאו", "הכי", "נשים", "חייבות"]
def context34bp7 : List String := ["אי", "הכי", "תפילין", "וראיה", "נמי", "שני", "כתובים", "הבאים", "כאחד", "ואין", "מלמדים", "צריכי", "דאי", "כתב", "רחמנא", "תפילין", "ולא", "כתב", "ראיה", "הוה", "אמינא", "נילף", "ראיה", "ראיה", "מהקהל"]
def words : List String := paragraph3 ++ paragraph6

def localRule (analogy exclusion : Bool) := analogy && !exclusion
def mayGeneralize (repeated eachNeeded : Bool) := !repeated || eachNeeded

theorem collision (a : Bool) :
    ((context34bp2.drop 12).take 3 = ["זכורך", "להוציא", "הנשים"] ∧
     (context34bp7.drop 12).take 7 = ["דאי", "כתב", "רחמנא", "תפילין", "ולא", "כתב", "ראיה"] ∧
     (words.drop 1).take 5 = ["סד\"א", "נילף", "ראיה", "ראיה", "מהקהל"]) ∧
    (localRule a false ≠ localRule a true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem pairedSources (n : Bool) :
    ((context34bp7.drop 5).take 6 = ["שני", "כתובים", "הבאים", "כאחד", "ואין", "מלמדים"] ∧
     (words.drop 10).take 6 = ["מצה", "והקהל", "שני", "כתובים", "הבאים", "כאחד"] ∧
     (words.drop 21).take 2 = ["אין", "מלמדים"]) ∧
    (mayGeneralize true n ≠ mayGeneralize false n ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WhyAppearanceNeedsASeparateExclusion
