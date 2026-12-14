import VerifiedTalmud.Catalog
/-! 6a:4–6. The flags mark that she was permitted to her husband and became forbidden to him. She was never permitted to him, so she did not become forbidden. -/
namespace Talmud.ForbiddenToTheOnePermitted
open Catalog

def paragraph4 : List String := ["רבא", "אמר", "ק\"ו", "אם", "נאסרה", "במותר", "לה", "באסור", "לה", "לא", "כל", "שכן"]
def paragraph5 : List String := ["אמר", "ליה", "אביי", "אלא", "מעתה", "כ\"ג", "שקידש", "את", "האלמנה", "ומת", "ויש", "לו", "אח", "כהן", "הדיוט", "לא", "תתיבם", "אם", "נאסרה", "במותר", "לה", "באסור", "לה", "לא", "כל", "שכן"]
def paragraph6 : List String := ["נאסרה", "הא", "אסירא", "וקיימא", "מותר", "לה", "אסור", "לה", "הוא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev inferenceApplies (wasPermitted becameForbidden : Bool) := wasPermitted && becameForbidden

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 9 = ["אם", "נאסרה", "במותר", "לה", "באסור", "לה", "לא", "כל", "שכן"]) ∧
    (inferenceApplies true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 4 = ["נאסרה", "הא", "אסירא", "וקיימא"]) ∧
    (inferenceApplies false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ForbiddenToTheOnePermitted
