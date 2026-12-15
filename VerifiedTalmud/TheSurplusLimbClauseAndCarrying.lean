import VerifiedTalmud.Catalog
/-! 54a:3–4. Track only novelty relative to the contact rule for a barley-sized bone, leaving actual liability disputed. With the threshold met, transferring the clause to carrying avoids duplication of contact. -/
namespace Talmud.TheSurplusLimbClauseAndCarrying
open Catalog

def paragraph3 : List String := ["האי", "אבר", "מן", "המת", "היכי", "דמי", "אי", "דאית", "ביה", "עצם", "כשעורה", "היינו", "הנוגע", "בעצם", "אלא", "דלית", "ביה", "עצם", "כשעורה", "ואפי'", "הכי", "רחמנא", "רבייה"]
def paragraph4 : List String := ["אמר", "לך", "ר'", "יוחנן", "לעולם", "דאית", "ביה", "ואם", "אינו", "ענין", "למגעו", "תנהו", "ענין", "למשאו:"]

def words : List String := paragraph3 ++ paragraph4
abbrev addedCase (boneLarge carrying : Bool) := !boneLarge || carrying
abbrev newContact (boneLarge : Bool) := addedCase boneLarge false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 8 = ["אי", "דאית", "ביה", "עצם", "כשעורה", "היינו", "הנוגע", "בעצם"] ∧
     (words.drop 14).take 5 = ["אלא", "דלית", "ביה", "עצם", "כשעורה"]) ∧
    (newContact b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 14 = ["אמר", "לך", "ר'", "יוחנן", "לעולם", "דאית", "ביה", "ואם", "אינו", "ענין", "למגעו", "תנהו", "ענין", "למשאו:"]) ∧
    (addedCase true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheSurplusLimbClauseAndCarrying
