import VerifiedTalmud.Catalog
/-! 53a:19–20. Flags: visible damage, a physical act on the item, and the view that invisible damage counts. With a physical act the worker would be liable in court. The cases involve no physical act on the item: the heifer was brought in only to suckle, the water used as weights. No court liability follows on either view. -/
namespace Talmud.WorkWithPurificationWater
open Catalog

def paragraph19 : List String := ["מתיב", "רבי", "אלעזר", "העושה", "מלאכה", "במי", "חטאת", "ובפרת", "חטאת", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים", "ואי", "אמרת", "היזק", "שאינו", "ניכר", "שמיה", "היזק", "בדיני", "אדם", "נמי", "לחייב"]
def paragraph20 : List String := ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "פרה", "שהכניסה", "לרבקה", "על", "מנת", "שתינק", "ותדוש", "מי", "חטאת", "ששקל", "בהן", "משקלות"]

def words : List String := paragraph19 ++ paragraph20
abbrev courtLiable (visibleDamage physicalAct invisibleCounts : Bool) := visibleDamage || (physicalAct && invisibleCounts)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["מתיב", "רבי", "אלעזר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 11 = ["ואי", "אמרת", "היזק", "שאינו", "ניכר", "שמיה", "היזק", "בדיני", "אדם", "נמי", "לחייב"]) ∧
    (courtLiable false true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 32).take 7 = ["פרה", "שהכניסה", "לרבקה", "על", "מנת", "שתינק", "ותדוש"]) ∧
    (courtLiable false false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WorkWithPurificationWater
