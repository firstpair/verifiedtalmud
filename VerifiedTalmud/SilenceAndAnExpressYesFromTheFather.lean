import VerifiedTalmud.Catalog
/-! 73b:14. None represents silence. The first interpretation takes absence of protest as sufficient. In the alternative an express yes is necessary. Both readings agree for an express yes or no. -/
namespace Talmud.SilenceAndAnExpressYesFromTheFather
open Catalog

def words : List String := ["התם", "בהא", "קמיפלגי", "מ\"ס", "על", "מנת", "שירצה", "האב", "ע\"מ", "שישתוק", "האב", "והא", "שתיק", "ליה", "ומ\"ס", "ע\"מ", "שיאמר", "אבא", "הן", "והא", "לא", "אמר", "אבא", "הן"]

abbrev consent122 (spoken : Bool) (answer : Option Bool) := if spoken then answer == some true else answer != some false

theorem textualCase  :
    ((words.drop 4).take 10 = ["על", "מנת", "שירצה", "האב", "ע\"מ", "שישתוק", "האב", "והא", "שתיק", "ליה"]) ∧
    (consent122 false none = true ∧ consent122 false (some false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Option Bool) :
    ((words.drop 14).take 10 = ["ומ\"ס", "ע\"מ", "שיאמר", "אבא", "הן", "והא", "לא", "אמר", "אבא", "הן"]) ∧
    (consent122 true a ≠ consent122 false a ↔ a = none) := by
  refine ⟨by decide, ?_⟩
  cases a with
  | none => decide
  | some b => cases b <;> decide

end Talmud.SilenceAndAnExpressYesFromTheFather
