import VerifiedTalmud.Catalog
/-! 72b:1–4. Keep the two schools distinct from their founders. None represents an unresolved second sighting, some false a definite pure result. The response redirects the analogy to the partner. Test the contingent rule for the intervening items, without applying it to the woman herself. -/
namespace Talmud.SuspensionBetweenTheTwoSightings
open Catalog

def paragraph1 : List String := ["ותניא", "המסיט", "את", "הראייה", "ב\"ש", "אומרים", "תולין", "וב\"ה", "מטהרין"]
def paragraph2 : List String := ["משכבות", "ומושבות", "שבין", "ראייה", "ראשונה", "לראייה", "שנייה", "ב\"ש", "תולין", "וב\"ה", "מטהרין"]
def paragraph3 : List String := ["וקתני", "רישא", "הרואה", "ראייה", "אחת", "של", "זוב", "ב\"ש", "אומרים", "כשומרת", "יום", "כנגד", "יום", "אלמא", "שומרת", "יום", "כנגד", "יום", "לב\"ש", "תולין"]
def paragraph4 : List String := ["לא", "תימא", "שומרת", "יום", "כנגד", "יום", "אלא", "אימא", "כבועל", "שומרת", "יום", "כנגד", "יום"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev pending (shammai : Bool) (later : Option Bool) := if shammai then later else some false

theorem textualCase  :
    ((words.drop 1).take 8 = ["המסיט", "את", "הראייה", "ב\"ש", "אומרים", "תולין", "וב\"ה", "מטהרין"] ∧
     (words.drop 9).take 11 = ["משכבות", "ומושבות", "שבין", "ראייה", "ראשונה", "לראייה", "שנייה", "ב\"ש", "תולין", "וב\"ה", "מטהרין"]) ∧
    (pending true none = none ∧ pending false none = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 29).take 4 = ["כשומרת", "יום", "כנגד", "יום"] ∧
     (words.drop 46).take 7 = ["אלא", "אימא", "כבועל", "שומרת", "יום", "כנגד", "יום"]) ∧
    (pending true (some b) ≠ pending false (some b) ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SuspensionBetweenTheTwoSightings
