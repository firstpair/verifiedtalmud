import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 88b:3–4. For cucumbers or gourds use Asi’s explanation about losing the blossom. Compare a test taking no account of place with the proposed requirement that completion occur inside. Keep the blossom attached, then test what changes if it falls indoors. Leave the following objection about phrasing open. -/
namespace Talmud.TheBlossomAndTheCourtyard
open Catalog

def paragraph3 : List String := ["מתיב", "מר", "זוטרא", "איזהו", "גורנן", "למעשרות", "בקישואים", "ובדלועים", "משיפקסו", "ואמר", "רבי", "אסי", "משינטל", "פיקס", "שלהן", "מאי", "לאו", "משיפקסו", "אפי'", "בשדה"]
def paragraph4 : List String := ["לא", "משיפקסו", "בבית", "אי", "הכי", "משיפקסו", "עד", "שיפקסו", "מיבעי", "ליה"]
def words : List String := paragraph3 ++ paragraph4

def trigger (requiresHouse inside lost : Bool) := lost && (!requiresHouse || inside)

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 1).take 2 = ["מר", "זוטרא"]) else
  if p = «rabbi-asi-gourds» then decide ((words.drop 10).take 2 = ["רבי", "אסי"]) else
  false

theorem placeOfCompletion (i l : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rabbi-asi-gourds» = true ∧
     (words.drop 0).take 3 = ["מתיב", "מר", "זוטרא"] ∧
     (words.drop 9).take 11 = ["ואמר", "רבי", "אסי", "משינטל", "פיקס", "שלהן", "מאי", "לאו", "משיפקסו", "אפי'", "בשדה"] ∧
     (words.drop 20).take 3 = ["לא", "משיפקסו", "בבית"]) ∧
    (trigger true i l ≠ trigger false i l ↔ l = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases l <;> decide

theorem locationAlone (r : Bool) :
    (inPassage «rabbi-asi-gourds» = true ∧
     (words.drop 12).take 3 = ["משינטל", "פיקס", "שלהן"] ∧
     (words.drop 20).take 3 = ["לא", "משיפקסו", "בבית"]) ∧
    (trigger r true false = false ∧ trigger r true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheBlossomAndTheCourtyard
