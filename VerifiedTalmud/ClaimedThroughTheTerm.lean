import VerifiedTalmud.Catalog
/-! 113a:3–4. A true flag means witnesses saw the worker claim his wage through the whole period, as Abaye explains. Count days. The oath covers the day matching the claim; the rest of the period is separate. -/
namespace Talmud.ClaimedThroughTheTerm
open Catalog

def paragraph3 : List String := ["אם", "יש", "עדים", "שתבעו", "הרי", "זה", "נשבע", "ונוטל:", "והא", "קתבעו", "לקמן", "א\"ר", "אסי", "שתבעו", "בזמנו", "ודלמא", "לבתר", "הכי", "פרע", "אמר", "אביי", "שתבעו", "כל", "זמנו"]
def paragraph4 : List String := ["ולעולם", "לא", "פרע", "ליה", "א\"ר", "חמא", "בר", "עוקבא", "כנגד", "אותו", "היום", "של", "תביעה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayHavePaid (claimedWholeTerm : Bool) := !claimedWholeTerm

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 19).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 3 = ["שתבעו", "כל", "זמנו"]) ∧
    (mayHavePaid c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d t : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 32).take 5 = ["כנגד", "אותו", "היום", "של", "תביעה:"]) ∧
    (d ≤ t → (t - d) + d = t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ClaimedThroughTheTerm
