import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 63a:3–4. Index the reports by the two periods. One can affirm a ruling under Hisda and deny one under Huna without assigning opposite outcomes to the same period. Within these two reports, agreement about whether a ruling was issued identifies the same period. No general rule about other teachers is required. -/
namespace Talmud.HunaAndHisdaInTheTwoReportsOfRuling
open Catalog

def paragraph3 : List String := ["א\"ל", "והא", "רב", "המנונא", "אורי", "בחרתא", "דארגז", "בשני", "דרב", "חסדא", "אמר", "ליה", "לאו", "אורי", "אתמר"]
def paragraph4 : List String := ["אמר", "ליה", "אתמר", "אורי", "ואתמר", "לא", "אורי", "בשני", "דרב", "הונא", "רביה", "הוא", "דלא", "אורי", "ואורי", "בשני", "דרב", "חסדא", "דתלמיד", "חבר", "דיליה", "הוה", "ואנא", "נמי", "תלמיד", "חבר", "דמר", "אנא"]

def words : List String := paragraph3 ++ paragraph4
abbrev ruling (teacher : Person) := teacher = «rav-chisda»

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 23).take 2 = ["דרב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 8).take 2 = ["דרב", "חסדא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((paragraph3.drop 2).take 2 = ["רב", "המנונא"]) else
  false

theorem textualCase  :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 17).take 5 = ["אתמר", "אורי", "ואתמר", "לא", "אורי"] ∧
     (words.drop 22).take 4 = ["בשני", "דרב", "הונא", "רביה"] ∧
     (words.drop 29).take 4 = ["ואורי", "בשני", "דרב", "חסדא"]) ∧
    (ruling «rav-chisda» ∧ ¬ ruling «rav-huna» ∧ «rav-chisda» ≠ «rav-huna»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p q : Person) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 25).take 4 = ["רביה", "הוא", "דלא", "אורי"] ∧
     (words.drop 33).take 4 = ["דתלמיד", "חבר", "דיליה", "הוה"]) ∧
    ((p = «rav-huna» ∨ p = «rav-chisda») → (q = «rav-huna» ∨ q = «rav-chisda») → ((ruling p ↔ ruling q) ↔ p = q))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) (rfl|rfl) <;> unfold ruling <;> decide

end Talmud.HunaAndHisdaInTheTwoReportsOfRuling
