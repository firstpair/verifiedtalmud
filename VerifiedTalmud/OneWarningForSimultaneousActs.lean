import VerifiedTalmud.Catalog
/-! 20b:1. Compare a single continuing warning with one effective warning per act. Include zero as the empty case. The answer counts each of five simultaneous results separately despite a single utterance. Compare the excess over a continuing course with the same number of results. -/
namespace Talmud.OneWarningForSimultaneousActs
open Catalog

def words : List String := ["אלא", "בחדא", "התראה", "מי", "מחייב", "והתנן", "נזיר", "שהיה", "שותה", "יין", "כל", "היום", "אינו", "חייב", "אלא", "אחת", "אמרו", "לו", "אל", "תשתה", "אל", "תשתה", "והוא", "שותה", "חייב", "על", "כל", "אחת", "ואחת", "לא", "צריכא", "דסך", "חמש", "אצבעותיו", "נשא", "ואותבינהו", "בבת", "אחת", "דהויא", "ליה", "התראה", "לכל", "חדא", "וחדא"]

abbrev count1963 (distinctWarnings : Bool) (acts : Nat) := if distinctWarnings then acts else min acts 1

theorem textualCase (n : Nat) :
    ((words.drop 6).take 10 = ["נזיר", "שהיה", "שותה", "יין", "כל", "היום", "אינו", "חייב", "אלא", "אחת"] ∧
     (words.drop 24).take 5 = ["חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (count1963 true n > count1963 false n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [count1963] <;> omega

theorem consequence (n : Nat) :
    ((words.drop 36).take 8 = ["בבת", "אחת", "דהויא", "ליה", "התראה", "לכל", "חדא", "וחדא"]) ∧
    (n = 5 → count1963 true n - count1963 false n = 4) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst n
  decide

end Talmud.OneWarningForSimultaneousActs
