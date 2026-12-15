import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 109b:13. Identify the two sons in this account and distinguish nomination from actual succession. Measure the stated age difference in half years from any common origin. -/
namespace Talmud.SeniorityAndTheNominationOfOnias
open Catalog

def words : List String := ["בשעת", "פטירתו", "אמר", "להם", "חוניו", "בני", "ישמש", "תחתי", "נתקנא", "בו", "שמעי", "אחיו", "שהיה", "גדול", "ממנו", "שתי", "שנים", "ומחצה", "אמר", "לו", "בא", "ואלמדך", "סדר", "עבודה", "הלבישו", "באונקלי", "וחגרו", "בצילצול", "העמידו", "אצל", "המזבח", "אמר", "להם", "לאחיו", "הכהנים", "ראו", "מה", "נדר", "זה", "וקיים", "לאהובתו", "אותו", "היום", "שאשתמש", "בכהונה", "גדולה", "אלבוש", "באונקלי", "שליכי", "ואחגור", "בצילצול", "שליכי"]

abbrev nominee := «חוניו»
abbrev olderBrother := «shimi-brother-of-onias»
abbrev seniorAge (younger : Nat) := younger + 2 * 2 + 1

def inPassage (p : Person) : Bool :=
  if p = «חוניו» then decide ((words.drop 4).take 1 = ["חוניו"]) else
  if p = «shimi-brother-of-onias» then decide ((words.drop 10).take 1 = ["שמעי"]) else
  false

theorem textualCase  :
    (inPassage «חוניו» = true ∧
     inPassage «shimi-brother-of-onias» = true ∧
     (words.drop 4).take 4 = ["חוניו", "בני", "ישמש", "תחתי"] ∧
     (words.drop 8).take 4 = ["נתקנא", "בו", "שמעי", "אחיו"]) ∧
    (nominee ≠ olderBrother) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «חוניו» = true ∧
     inPassage «shimi-brother-of-onias» = true ∧
     (words.drop 12).take 6 = ["שהיה", "גדול", "ממנו", "שתי", "שנים", "ומחצה"]) ∧
    (n + 4 < seniorAge n ∧ seniorAge n < n + 6) := by
  refine ⟨by decide, ?_⟩
  unfold seniorAge
  omega

end Talmud.SeniorityAndTheNominationOfOnias
