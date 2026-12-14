import VerifiedTalmud.Catalog
/-! 64b:1–3. A true flag selects Rabbi Akiva’s view. Where the owner sold the pit to another, the buyer needs to purchase a path exactly on the view that the seller did not sell generously. -/
namespace Talmud.GenerousSellerDispute
open Catalog

def paragraph1 : List String := ["דרבי", "עקיבא", "סבר", "מוכר", "בעין", "יפה", "מוכר", "ורבנן", "סברי", "מוכר", "בעין", "רעה", "מוכר", "ודקאמר", "נמי", "בעלמא", "ר'", "עקיבא", "לטעמיה", "דאמר", "מוכר", "בעין", "יפה", "מוכר", "מהכא"]
def paragraph2 : List String := ["ממאי", "דלמא", "רבי", "עקיבא", "סבר", "אין", "אדם", "רוצה", "שיתן", "מעותיו", "וידרסוהו", "אחרים", "ורבנן", "סברי", "אין", "אדם", "רוצה", "שיטול", "מעות", "ויפרח", "באויר"]
def paragraph3 : List String := ["ואלא", "מסיפא", "מכרן", "לאחר", "ר'", "עקיבא", "אומר", "אינו", "צריך", "ליקח", "לו", "דרך", "וחכמים", "אומרים", "צריך"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev generous (akiva : Bool) := akiva
abbrev buyerNeedsPath (akiva : Bool) := !akiva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["דרבי", "עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 13 = ["דרבי", "עקיבא", "סבר", "מוכר", "בעין", "יפה", "מוכר", "ורבנן", "סברי", "מוכר", "בעין", "רעה", "מוכר"]) ∧
    (generous a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 53).take 8 = ["אינו", "צריך", "ליקח", "לו", "דרך", "וחכמים", "אומרים", "צריך"]) ∧
    (buyerNeedsPath a = true ↔ generous a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GenerousSellerDispute
