import VerifiedTalmud.Catalog
/-! 135b:2–3. Outcome 0 means the enhancement stays with the man’s heirs as property from elsewhere, 2 that the question is left unresolved, 3 that it is not this question. The flags say the enhancement reaches the shoulders, ready to harvest, and that the property gained it by itself. Rava’s dilemma stands unresolved (teiku). -/
namespace Talmud.EnhancementOfReturnedProperty
open Catalog

def paragraph2 : List String := ["מת", "יחזרו", "נכסים", "למקומן:", "בעי", "רבא", "שבח", "ששבחו", "נכסים", "מאליהם", "מהו"]
def paragraph3 : List String := ["בשבח", "המגיע", "לכתפים", "לא", "תיבעי", "לך", "דכי", "נפלו", "לו", "נכסים", "ממקום", "אחר", "דמי", "כי", "תיבעי", "לך", "בשבח", "שאינו", "מגיע", "לכתפים", "כגון", "דיקלא", "ואלים", "ארעא", "ואסקא", "שרטון", "מאי", "תיקו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev outcome (reachesShoulders growsAlone : Bool) : Nat := if !growsAlone then 3 else if reachesShoulders then 0 else 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 3 = ["בעי", "רבא", "שבח"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["בשבח", "המגיע", "לכתפים", "לא", "תיבעי", "לך"]) ∧
    (outcome true true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 7 = ["כגון", "דיקלא", "ואלים", "ארעא", "ואסקא", "שרטון", "מאי"]) ∧
    (outcome false true = 2 ∧ outcome r false = 3) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.EnhancementOfReturnedProperty
