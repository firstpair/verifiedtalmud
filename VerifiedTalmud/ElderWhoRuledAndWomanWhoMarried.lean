import VerifiedTalmud.Catalog
/-! 2a:4–5. One who returned to his town and taught as before is exempt; one who ruled that others should act is liable. The first flag marks teaching, the second a ruling to act. She is liable to an offering for her misconduct, because the court permitted her only to marry. -/
namespace Talmud.ElderWhoRuledAndWomanWhoMarried
open Catalog

def paragraph4 : List String := ["אמר", "אביי", "אף", "אנן", "נמי", "תנינא", "חזר", "לעירו", "שנה", "ולימד", "כדרך", "שלימד", "פטור", "הורה", "לעשות", "חייב"]
def paragraph5 : List String := ["א\"ר", "אבא", "אף", "אנן", "נמי", "תנינא", "הורו", "לה", "ב\"ד", "להנשא", "והלכה", "וקלקלה", "חייבת", "בקרבן", "שלא", "התירו", "לה", "אלא", "להנשא"]

def words : List String := paragraph4 ++ paragraph5
abbrev elderLiable (taughtAsBefore ruledToAct : Bool) := ruledToAct
abbrev womanLiable (permittedToMarry actedBeyondPermission : Bool) := actedBeyondPermission

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-abba» then decide ((words.drop 17).take 1 = ["אבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 8).take 5 = ["שנה", "ולימד", "כדרך", "שלימד", "פטור"]) ∧
    (elderLiable true false = false ∧ elderLiable false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 30).take 5 = ["שלא", "התירו", "לה", "אלא", "להנשא"]) ∧
    (womanLiable true true = true ∧ womanLiable true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElderWhoRuledAndWomanWhoMarried
