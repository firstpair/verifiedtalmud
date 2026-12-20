import VerifiedTalmud.Catalog
import VerifiedTalmud.FourPatternsOfAwareness
/-! 14a:12–13, 14a:14, 14a:15–16. For eating sacred food fix knowledge at the endpoints. A lapse about either fact suffices and the joint lapse remains in the same individual class. Apply the same disjunction to entering a consecrated place. Restricting to such places makes a difference precisely when the lapse and the missing boundary condition coincide. Hold the remaining authorities, singing and procession fixed. Require the stated court size and number of thanksgiving offerings separately for recognition of the extension. -/
namespace Talmud.TwoLapsesAndAnExtendedCourtyard
open Catalog

def paragraph12 : List String := ["מתני׳", "ידיעות", "הטומאה", "שתים", "שהן", "ארבע", "נטמא", "וידע", "ונעלמה", "ממנו", "הטומאה", "וזכור", "את", "הקדש"]
def paragraph13 : List String := ["נעלם", "ממנו", "הקדש", "וזכור", "את", "הטומאה", "נעלמו", "ממנו", "זה", "וזה", "ואכל", "את", "הקדש", "ולא", "ידע", "ומשאכל", "ידע", "הרי", "זה", "בעולה", "ויורד"]
def paragraph14 : List String := ["נטמא", "וידע", "ונעלמה", "ממנו", "טומאה", "וזכור", "את", "המקדש", "נעלם", "ממנו", "מקדש", "וזכור", "את", "הטומאה", "נעלם", "ממנו", "זה", "וזה", "ונכנס", "למקדש", "ולא", "ידע", "ומשיצא", "ידע", "הרי", "זה", "בעולה", "ויורד:"]
def paragraph15 : List String := ["אחד", "הנכנס", "לעזרה", "ואחד", "הנכנס", "לתוספת", "העזרה", "שאין", "מוסיפין", "על", "העיר", "ועל", "העזרות", "אלא", "במלך", "ונביא", "ואורים", "ותומים", "וסנהדרין", "של", "שבעים", "ואחד", "ובשתי", "תודות", "ובשיר"]
def paragraph16 : List String := ["ובית", "דין", "מהלכין", "ושתי", "תודות", "אחריהן", "וכל", "ישראל", "אחריהם"]
def context14bp1 : List String := ["הפנימית", "נאכלת", "והחיצונה", "נשרפת", "וכל", "שלא", "נעשית", "בכל", "אלו", "הנכנס", "לשם", "אין", "חייב", "עליה:"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16

open FourPatternsOfAwareness
def charge (place forgottenPurity forgottenStatus : Bool) :=
  place && (forgottenPurity || forgottenStatus)
def complete (authority ritual : Bool) (members loaves : Nat) :=
  authority && ritual && decide (members = 71 ∧ loaves = 2)

theorem oneOrBoth (p f : Bool) :
    ((words.drop 6).take 8 = ["נטמא", "וידע", "ונעלמה", "ממנו", "הטומאה", "וזכור", "את", "הקדש"] ∧
     (words.drop 20).take 11 = ["נעלמו", "ממנו", "זה", "וזה", "ואכל", "את", "הקדש", "ולא", "ידע", "ומשאכל", "ידע"]) ∧
    ((charge true p f = true ↔ p = true ∨ f = true) ∧ response true true = .individual) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

theorem sanctuaryParallel (inScope p m : Bool) :
    ((words.drop 43).take 6 = ["נעלם", "ממנו", "מקדש", "וזכור", "את", "הטומאה"] ∧
     (words.drop 57).take 6 = ["ומשיצא", "ידע", "הרי", "זה", "בעולה", "ויורד:"]) ∧
    (charge inScope p m ≠ charge true p m ↔ inScope = false ∧ (p = true ∨ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases inScope <;> cases p <;> cases m <;> decide

theorem extendedBoundary (n k : Nat) :
    ((context14bp1.drop 0).take 4 = ["הפנימית", "נאכלת", "והחיצונה", "נשרפת"] ∧
     (context14bp1.drop 4).take 10 = ["וכל", "שלא", "נעשית", "בכל", "אלו", "הנכנס", "לשם", "אין", "חייב", "עליה:"] ∧
     (words.drop 70).take 6 = ["שאין", "מוסיפין", "על", "העיר", "ועל", "העזרות"] ∧
     (words.drop 88).take 9 = ["ובית", "דין", "מהלכין", "ושתי", "תודות", "אחריהן", "וכל", "ישראל", "אחריהם"]) ∧
    (n + k = 73 → (complete true true n k = true ↔ n = 71)) := by
  refine ⟨by decide, ?_⟩
  simp [complete] <;> omega

end Talmud.TwoLapsesAndAnExtendedCourtyard
