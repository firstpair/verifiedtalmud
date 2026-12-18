import VerifiedTalmud.Catalog
/-! 49b:1–3. Assume the same-day preference has ruled out a same-day shortage. Under scarcity read independence as equal choice between today’s additional offering and tomorrow’s daily one. When enough animals are present the evidence can concern a preferred order whose reversal does not invalidate the service. Either answer to the separate scarcity question fits. -/
namespace Talmud.AbayeSeparatesPriorityFromValidity
open Catalog

def paragraph1 : List String := ["אלא", "פשיטא", "דלית", "ליה", "ואי", "דיומיה", "אמאי", "תדיר", "ומקודש", "תדיר", "עדיף"]
def paragraph2 : List String := ["אלא", "לאו", "דלמחר", "וקתני", "אין", "מעכבין", "זה", "את", "זה", "אלמא", "כי", "הדדי", "נינהו"]
def paragraph3 : List String := ["אמר", "ליה", "אביי", "לעולם", "דאית", "להו", "ולקדם", "ודקא", "קשיא", "לך", "שלא", "יהא", "דבר", "קודם", "מצוה", "בעלמא", "הוא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev evidence1427 (enough equalChoice orderInvalidates : Bool) := if enough then !orderInvalidates else equalChoice

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 26).take 1 = ["אביי"]) else
  false

theorem textualCase (e i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 7 = ["ואי", "דיומיה", "אמאי", "תדיר", "ומקודש", "תדיר", "עדיף"] ∧
     (words.drop 11).take 9 = ["אלא", "לאו", "דלמחר", "וקתני", "אין", "מעכבין", "זה", "את", "זה"]) ∧
    (evidence1427 false e i = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

theorem consequence (e : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 24).take 7 = ["אמר", "ליה", "אביי", "לעולם", "דאית", "להו", "ולקדם"] ∧
     (words.drop 38).take 3 = ["מצוה", "בעלמא", "הוא"]) ∧
    (evidence1427 true e false = true ∧ evidence1427 true e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AbayeSeparatesPriorityFromValidity
