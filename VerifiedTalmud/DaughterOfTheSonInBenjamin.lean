import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 116a:3–5. The first flag marks the stipulation, the second inheritance alongside the brothers of her father. The inputs mark a son, a student, and the view that counts students. The Gemara does not say which sage holds which view. -/
namespace Talmud.DaughterOfTheSonInBenjamin
open Catalog

def paragraph3 : List String := ["אמר", "רבי", "יצחק", "דבי", "רבי", "אמי", "מלמד", "שהתנו", "על", "שבט", "בנימין", "שלא", "תירש", "בת", "הבן", "עם", "האחין"]
def paragraph4 : List String := ["אמר", "רבי", "יוחנן", "משום", "ר'", "שמעון", "בן", "יוחאי", "כל", "שאינו", "מניח", "בן", "ליורשו", "הקדוש", "ברוך", "הוא", "מלא", "עליו", "עברה", "כתיב", "הכא", "(במדבר", "כז,", "ח)", "והעברתם", "את", "נחלתו", "וכתיב", "התם", "(צפניה", "א,", "טו)", "יום", "עברה", "היום", "ההוא"]
def paragraph5 : List String := ["(תהלים", "נה,", "כ)", "אשר", "אין", "חליפות", "למו", "ולא", "יראו", "אלהים", "רבי", "יוחנן", "ורבי", "יהושע", "בן", "לוי", "חד", "אמר", "כל", "שאינו", "מניח", "בן", "וחד", "אמר", "כל", "שאינו", "מניח", "תלמיד"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev daughterOfSonInherits (benjaminRule withBrothers : Bool) := !(benjaminRule && withBrothers)
abbrev lacksSuccessor (leftSon leftStudent studentView : Bool) := if studentView then !leftStudent else !leftSon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-of-the-school-of-rabbi-ami» then decide ((words.drop 2).take 4 = ["יצחק", "דבי", "רבי", "אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 4 = ["אמר", "רבי", "יוחנן", "משום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 3 = ["שמעון", "בן", "יוחאי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 66).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (b w : Bool) :
    (inPassage «rabbi-yitzhak-of-the-school-of-rabbi-ami» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 11).take 6 = ["שלא", "תירש", "בת", "הבן", "עם", "האחין"]) ∧
    (daughterOfSonInherits b w = false ↔ (b = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak-of-the-school-of-rabbi-ami» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 69).take 12 = ["חד", "אמר", "כל", "שאינו", "מניח", "בן", "וחד", "אמר", "כל", "שאינו", "מניח", "תלמיד"]) ∧
    (lacksSuccessor false true false = true ∧ lacksSuccessor false true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaughterOfTheSonInBenjamin
