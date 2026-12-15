import VerifiedTalmud.Catalog
/-! 49a:4. Assume valid agency and isolate place. Rabbi Elazar reads the place as guidance. The competing reading treats the named place as obligatory. -/
namespace Talmud.ReceiptElsewhereInKiddushin
open Catalog

def words : List String := ["ר'", "אלעזר", "דתנן", "האשה", "שאמרה", "התקבל", "לי", "גיטי", "ממקום", "פלוני", "וקבל", "לה", "גיטה", "ממקום", "אחר", "פסול", "ורבי", "אלעזר", "מכשיר", "אלמא", "קסבר", "מראה", "מקום", "היא", "לו"]

abbrev valid (guidance samePlace : Bool) := guidance || samePlace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 16).take 2 = ["ורבי", "אלעזר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 10).take 6 = ["וקבל", "לה", "גיטה", "ממקום", "אחר", "פסול"] ∧
     (words.drop 16).take 3 = ["ורבי", "אלעזר", "מכשיר"]) ∧
    (valid g false = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 19).take 6 = ["אלמא", "קסבר", "מראה", "מקום", "היא", "לו"]) ∧
    (valid true s = valid false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReceiptElsewhereInKiddushin
