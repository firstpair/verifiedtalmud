import VerifiedTalmud.Catalog
/-! 37b:8–9. Seven clean days: seven suffice, six do not. The first flag marks that they sent messengers, the second that they did so seven days ahead. Both. -/
namespace Talmud.SevenCleanDaysAfterAProposal
open Catalog

def paragraph8 : List String := ["והאמר", "רבא", "תבעוה", "לינשא", "ונתפייסה", "צריכה", "לישב", "שבעה", "נקיים"]
def paragraph9 : List String := ["רבנן", "שלוחייהו", "הוו", "משדרי", "ומודעי", "להו", "ואיבעית", "אימא", "לרבנן", "יחודי", "בעלמא", "הוא", "דמייחדי", "להו", "דאמר", "מר", "אינו", "דומה", "מי", "שיש", "לו", "פת", "בסלו", "למי", "שאין", "לו", "פת", "בסלו"]

def words : List String := paragraph8 ++ paragraph9
abbrev waited (days : Nat) : Bool := decide (7 ≤ days)
abbrev informed (messengers ahead : Bool) : Bool := messengers && ahead

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["תבעוה", "לינשא", "ונתפייסה", "צריכה", "לישב", "שבעה", "נקיים"]) ∧
    (waited 7 = true ∧ waited 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["רבנן", "שלוחייהו", "הוו", "משדרי", "ומודעי", "להו"]) ∧
    (informed m a = true ↔ m = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

end Talmud.SevenCleanDaysAfterAProposal
