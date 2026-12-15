import VerifiedTalmud.Catalog
/-! 10b:2–3. Designating two and finding three prohibits them; designating three and finding two permits, since one presumably flew off. They are prohibited unless those are the only fledglings there; the flags mark that only those are present and that they were found outside the nest. -/
namespace Talmud.FledglingsDesignatedAndFound
open Catalog

def paragraph2 : List String := ["מתני׳", "זמן", "שחורים", "ומצא", "לבנים", "לבנים", "ומצא", "שחורים", "שנים", "ומצא", "שלשה", "אסורים", "שלשה", "ומצא", "שנים", "מותרים"]
def paragraph3 : List String := ["בתוך", "הקן", "ומצא", "לפני", "הקן", "אסורין", "ואם", "אין", "שם", "אלא", "הם", "הרי", "אלו", "מותרים:"]

def words : List String := paragraph2 ++ paragraph3
abbrev permitted (designated found : Nat) : Bool := decide (found ≤ designated)
abbrev beforeNestOk (onlyThose : Bool) (moved : Bool) : Bool := !moved || onlyThose

theorem textualCase  :
    ((words.drop 8).take 4 = ["שנים", "ומצא", "שלשה", "אסורים"]) ∧
    (permitted 2 3 = false ∧ permitted 3 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m o : Bool) :
    ((words.drop 22).take 8 = ["ואם", "אין", "שם", "אלא", "הם", "הרי", "אלו", "מותרים:"]) ∧
    (beforeNestOk false true = false ∧ beforeNestOk true m = true ∧ beforeNestOk o false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases o <;> decide

end Talmud.FledglingsDesignatedAndFound
