import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 53a:22–24. The first flag marks the Judeans and the second study from one teacher. The first flag marks one who disclosed the tractate. The second marks the verse that those who fear God saw him and were glad. -/
namespace Talmud.DisclosingTheTractate
open Catalog

def paragraph22 : List String := ["בני", "יהודה", "גמרו", "מחד", "רבה", "נתקיימה", "תורתן", "בידם", "בני", "גליל", "דלא", "גמרי", "מחד", "רבה", "לא", "נתקיימה", "תורתן", "בידם"]
def paragraph23 : List String := ["רבינא", "אמר", "בני", "יהודה", "דגלו", "מסכתא", "נתקיימה", "תורתן", "בידם", "בני", "גליל", "דלא", "גלו", "מסכתא", "לא", "נתקיימה", "תורתן", "בידם"]
def paragraph24 : List String := ["דוד", "גלי", "מסכתא", "שאול", "לא", "גלי", "מסכתא", "דוד", "דגלי", "מסכתא", "כתיב", "ביה", "(תהלים", "קיט,", "עד)", "יראיך", "יראוני", "וישמחו", "שאול", "דלא", "גלי", "מסכתא", "כתיב", "ביה", "((שמואל", "א", "יד,", "מז)", "אל", "כל)", "אשר", "יפנה"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev fits (judean hasPractice : Bool) := judean == hasPractice
abbrev outcome (disclosed gladdened : Bool) := disclosed == gladdened

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 36).take 3 = ["דוד", "גלי", "מסכתא"]) else
  if p = «king-saul» then decide ((words.drop 39).take 3 = ["שאול", "לא", "גלי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph23.drop 0).take 1 = ["רבינא"]) else
  false

theorem textualCase (j p : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 2).take 6 = ["גמרו", "מחד", "רבה", "נתקיימה", "תורתן", "בידם"]) ∧
    (fits j p = true ↔ j = p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases j <;> cases p <;> decide

theorem consequence (d g : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 36).take 7 = ["דוד", "גלי", "מסכתא", "שאול", "לא", "גלי", "מסכתא"]) ∧
    (outcome d g = true ↔ d = g)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> decide

end Talmud.DisclosingTheTractate
