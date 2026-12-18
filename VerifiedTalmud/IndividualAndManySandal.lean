import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60b:19–20. The flag records that the nails lean. A true flag denotes the many. Rav Matna applies the rule against Rabbi Elazar son of Rabbi Shimon. -/
namespace Talmud.IndividualAndManySandal
open Catalog

def paragraph19 : List String := ["השתא", "דאתית", "להכי", "לרבי", "יוחנן", "נמי", "לא", "קשיא", "נוטה", "שאני"]
def paragraph20 : List String := ["אמר", "רב", "מתנה", "ואמרי", "לה", "אמר", "רב", "אחדבוי", "בר", "מתנה", "אמר", "רב", "מתנה", "אין", "הלכה", "כר'", "אלעזר", "בר'", "שמעון", "פשיטא", "יחיד", "ורבים", "הלכה", "כרבים", "מהו", "דתימא", "מסתברא", "טעמא", "דרבי", "אלעזר", "ברבי", "שמעון", "בהא", "קמ\"ל"]

def words : List String := paragraph19 ++ paragraph20
abbrev distinct (leaning : Bool) := leaning
abbrev followed (ofMany : Bool) := ofMany

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  if p = «rav-matenah» then decide ((words.drop 10).take 3 = ["אמר", "רב", "מתנה"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 39).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-ahadvoi-bar-mattana» then decide ((paragraph20.drop 6).take 4 = ["רב", "אחדבוי", "בר", "מתנה"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «rav-ahadvoi-bar-mattana» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 8).take 2 = ["נוטה", "שאני"]) ∧
    (distinct a = distinct b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (m : Bool) :
    (participant «rav-ahadvoi-bar-mattana» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 30).take 4 = ["יחיד", "ורבים", "הלכה", "כרבים"]) ∧
    (followed m = true ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.IndividualAndManySandal
