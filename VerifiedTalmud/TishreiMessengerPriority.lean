import VerifiedTalmud.Catalog
/-! 19b:8. Assume later communities would otherwise use the expected date and messengers arrive before the later festivals. The correction protects those observances. The preference in 19b:7 explains the plural festivals. If Elul ends as expected, the later dates are already correct. -/
namespace Talmud.TishreiMessengerPriority
open Catalog

def words : List String := ["דיקא", "נמי", "דקתני", "על", "תשרי", "מפני", "תקנת", "המועדות", "ש\"מ:"]

def context19bp7 : List String := ["הא", "מיקלקל", "ר\"ה", "מוטב", "תיקלקל", "ראש", "השנה", "ולא", "יתקלקלו", "כולהו", "מועדות"]
def protectsLaterDates (messengers : Bool) (elulExtended : Bool) := !elulExtended || messengers

theorem textualCase  :
    ((words.drop 3).take 5 = ["על", "תשרי", "מפני", "תקנת", "המועדות"]) ∧
    ((context19bp7.drop 3).take 8 = ["מוטב", "תיקלקל", "ראש", "השנה", "ולא", "יתקלקלו", "כולהו", "מועדות"] ∧ (protectsLaterDates true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (extended : Bool) :
    ((words.drop 0).take 3 = ["דיקא", "נמי", "דקתני"] ∧
     (words.drop 5).take 3 = ["מפני", "תקנת", "המועדות"]) ∧
    ((context19bp7.drop 3).take 8 = ["מוטב", "תיקלקל", "ראש", "השנה", "ולא", "יתקלקלו", "כולהו", "מועדות"] ∧ (protectsLaterDates true extended ≠ protectsLaterDates false extended ↔ extended = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases extended <;> decide

end Talmud.TishreiMessengerPriority
