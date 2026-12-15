import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 131b:3–6. For all of these “leaving” is written, so the owner has no benefit of discretion; for the poor man’s tithe “giving” is written, and he does. The flags mark “leaving” and “giving”. Rabbi Il’a derives “to the stranger” here from “to the stranger” there: as a poor man is warned about his own gifts there, so here. The flag marks a poor owner. -/
namespace Talmud.IlaOnThePoorPersonsOwnTithe
open Catalog

def paragraph3 : List String := ["וכולן", "אין", "בהן", "טובת", "הנאה", "לבעלים", "מאי", "טעמא", "עזיבה", "כתיבא", "בהו"]
def paragraph4 : List String := ["ואפי'", "עני", "שבישראל", "מוציאין", "אותו", "מידו", "דכתיב", "ולקט", "קצירך", "לא", "תלקט", "לעני", "ולגר", "תעזוב", "אותם", "להזהיר", "עני", "על", "שלו"]
def paragraph5 : List String := ["ומעשר", "עני", "המתחלק", "בתוך", "הבית", "יש", "בו", "טובת", "הנאה", "לבעלים", "מאי", "טעמא", "נתינה", "כתיבא", "ביה"]
def paragraph6 : List String := ["ואפי'", "עני", "שבישראל", "מוציאין", "אותו", "מידו", "דאמר", "ר'", "אילעא", "גמר", "לגר", "לגר", "מהתם", "מה", "להלן", "מוזהר", "עני", "על", "שלו", "אף", "כאן", "מוזהר", "עני", "על", "שלו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev ownerDiscretion (leaving giving : Bool) : Bool := giving && !leaving
abbrev courtTakes (p : Person) (poorOwner : Bool) : Bool := decide (p = «rabbi-ilaa») && poorOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((words.drop 52).take 2 = ["ר'", "אילעא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 0).take 11 = ["וכולן", "אין", "בהן", "טובת", "הנאה", "לבעלים", "מאי", "טעמא", "עזיבה", "כתיבא", "בהו"]) ∧
    (ownerDiscretion true g = false ∧ ownerDiscretion false true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 51).take 7 = ["דאמר", "ר'", "אילעא", "גמר", "לגר", "לגר", "מהתם"]) ∧
    (courtTakes «rabbi-ilaa» p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.IlaOnThePoorPersonsOwnTithe
