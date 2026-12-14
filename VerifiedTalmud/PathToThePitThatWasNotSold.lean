import VerifiedTalmud.Catalog
/-! 64b:4–5. The first flag selects Rabbi Akiva; the other two record the seller’s and the buyer’s intent. The first flag selects Rabbi Akiva rather than the Sages; the second marks a pit the seller kept. -/
namespace Talmud.PathToThePitThatWasNotSold
open Catalog

def paragraph4 : List String := ["דלמא", "בהאי", "פליגי", "דרבי", "עקיבא", "סבר", "בתר", "דעתא", "דלוקח", "אזלינן", "ורבנן", "סברי", "בתר", "דעתא", "דמוכר", "אזלינן"]
def paragraph5 : List String := ["ואלא", "מהא", "לא", "את", "הבור", "ולא", "את", "הגת", "ולא", "את", "השובך", "בין", "חרבין", "בין", "ישובין", "וצריך", "ליקח", "לו", "דרך", "דברי", "ר'", "עקיבא", "וחכמים", "אומרים", "אינו", "צריך"]

def words : List String := paragraph4 ++ paragraph5
abbrev followsBuyer (akiva sellerIntent buyerIntent : Bool) : Bool := if akiva then buyerIntent else sellerIntent
abbrev buysPath (akiva keptPit : Bool) : Bool := akiva && keptPit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 1 = ["עקיבא"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 4 = ["בתר", "דעתא", "דלוקח", "אזלינן"]) ∧
    (followsBuyer true s b = b ∧ followsBuyer false s b = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 4 = ["וצריך", "ליקח", "לו", "דרך"]) ∧
    (buysPath a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PathToThePitThatWasNotSold
