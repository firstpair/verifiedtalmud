import VerifiedTalmud.Catalog
/-! 163a:11. True means on the erasure. Test the text and signatures together, leaving other safeguards open. The objection includes new signatures. Track applicability of this clause alone. -/
namespace Talmud.RavsErasedDocumentAndTheObjection
open Catalog

def words : List String := ["וליחוש", "דלמא", "גייז", "ליה", "לעילא", "ומחיק", "ליה", "לטיוטא", "וכתב", "מאי", "דבעי", "ומחתים", "סהדי", "ואמר", "רב", "שטר", "הבא", "הוא", "ועדיו", "על", "המחק", "כשר"]

abbrev covered (text witnesses : Bool) := text && witnesses

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 13).take 2 = ["ואמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 15).take 7 = ["שטר", "הבא", "הוא", "ועדיו", "על", "המחק", "כשר"]) ∧
    (covered true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 8).take 5 = ["וכתב", "מאי", "דבעי", "ומחתים", "סהדי"]) ∧
    (covered true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RavsErasedDocumentAndTheObjection
