import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11b:7. A true flag means the husband knew of her condition before the marriage. Without prior knowledge all agree, so the cases differ exactly when knowledge differs. -/
namespace Talmud.RecognizedInjuryDispute
open Catalog

def words : List String := ["אמר", "רמי", "בר", "חמא", "מחלוקת", "כשהכיר", "בה", "דר\"מ", "מדמי", "לה", "לבוגרת", "ורבנן", "מדמו", "לה", "לבעולה", "אבל", "לא", "הכיר", "בה", "דברי", "הכל", "ולא", "כלום"]

abbrev disputed (knew : Bool) := knew

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["דר\"מ"]) else
  false

theorem textualCase (k : Bool) :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rami-b-hama» = true ∧
     (words.drop 4).take 3 = ["מחלוקת", "כשהכיר", "בה"]) ∧
    (disputed k = true ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (a b : Bool) :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rami-b-hama» = true ∧
     (words.drop 15).take 8 = ["אבל", "לא", "הכיר", "בה", "דברי", "הכל", "ולא", "כלום"]) ∧
    (disputed a ≠ disputed b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RecognizedInjuryDispute
