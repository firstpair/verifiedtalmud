import VerifiedTalmud.Catalog
/-! 75a:3–4. Each flag records whether a tanna holds a person liable when witnesses come after an admission. Both are taken to exempt after an admission. The flag records whether the admission was made in court. -/
namespace Talmud.FineAdmissionThenWitnesses
open Catalog

def paragraph3 : List String := ["מאי", "לאו", "תנאי", "היא", "האי", "תנא", "דאמר", "שכבר", "אין", "לך", "עדים", "סבר", "מודה", "בקנס", "ואחר", "כך", "באו", "עדים", "חייב", "והאי", "תנא", "דאמר", "שכבר", "הודית", "סבר", "מודה", "בקנס", "ואח\"כ", "באו", "עדים", "פטור"]
def paragraph4 : List String := ["לא", "דכ\"ע", "מודה", "בקנס", "ואח\"כ", "באו", "עדים", "פטור", "ובהא", "קמיפלגי", "האי", "תנא", "דאמר", "שכבר", "אין", "לך", "עדים", "סבר", "חוץ", "לב\"ד", "הוה", "והך", "תנא", "דאמר", "שכבר", "הודית", "סבר", "בבית", "דין", "הוה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev liableLater (rule : Bool) := rule
abbrev exempt (admittedInCourt : Bool) := admittedInCourt

theorem textualCase (a b : Bool) :
    ((words.drop 12).take 7 = ["מודה", "בקנס", "ואחר", "כך", "באו", "עדים", "חייב"]) ∧
    (liableLater a ≠ liableLater b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (c : Bool) :
    ((words.drop 57).take 4 = ["סבר", "בבית", "דין", "הוה:"]) ∧
    (exempt c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FineAdmissionThenWitnesses
