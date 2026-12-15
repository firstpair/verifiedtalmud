import VerifiedTalmud.Catalog
/-! 15b:5–6. Test the objection assuming that contact after detachment is necessary and all other conditions hold. Rav Yosef’s distinction is applied to deny continuing contact in the exceptional case while allowing it in the comparison. -/
namespace Talmud.SeparationAndSubsequentContact
open Catalog

def paragraph5 : List String := ["והתנן", "ערב", "פסח", "הולך", "לו", "אצל", "כו'", "ואי", "אמרת", "בשעת", "פרישתן", "הוכשר", "הא", "איכא", "נמי", "ההוא", "אבר", "המדולדל", "בשעת", "פרישתו", "מאדם", "נטמייה", "לאדם"]
def paragraph6 : List String := ["כדקאמר", "רב", "יוסף", "בניתזין", "בכל", "כחן", "הכא", "נמי", "בניתזין", "בכל", "כחן"]

def words : List String := paragraph5 ++ paragraph6
abbrev transmits (detached stillTouches : Bool) := detached && stillTouches

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 24).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 18).take 5 = ["בשעת", "פרישתו", "מאדם", "נטמייה", "לאדם"]) ∧
    (transmits true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 23).take 6 = ["כדקאמר", "רב", "יוסף", "בניתזין", "בכל", "כחן"] ∧
     (words.drop 29).take 5 = ["הכא", "נמי", "בניתזין", "בכל", "כחן"]) ∧
    (transmits true false = false ∧ transmits true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeparationAndSubsequentContact
