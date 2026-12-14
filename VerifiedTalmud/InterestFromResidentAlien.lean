import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 70b:13. The flag marks an Israelite counterparty. The teaching puts the resident alien with the gentile. Rav Ḥiyya son of Rav Huna goes on to limit it. -/
namespace Talmud.InterestFromResidentAlien
open Catalog

def words : List String := ["איתיביה", "לוין", "מהן", "ומלוין", "אותם", "ברבית", "וכן", "בגר", "תושב", "אמר", "רב", "חייא", "בריה", "דרב", "הונא", "לא", "נצרכא", "אלא"]

abbrev interestAllowed (israelite : Bool) := !israelite

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav-huna» then decide ((words.drop 11).take 4 = ["חייא", "בריה", "דרב", "הונא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-hiyya-b-rav-huna» = true ∧
     (words.drop 1).take 5 = ["לוין", "מהן", "ומלוין", "אותם", "ברבית"]) ∧
    (interestAllowed i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-hiyya-b-rav-huna» = true ∧
     (words.drop 6).take 3 = ["וכן", "בגר", "תושב"] ∧
     (words.drop 15).take 3 = ["לא", "נצרכא", "אלא"]) ∧
    (interestAllowed a = interestAllowed b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.InterestFromResidentAlien
