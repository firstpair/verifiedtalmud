import VerifiedTalmud.Catalog
/-! 61b:11. The first flag marks a priest, the second that she was seduced while married. We fear she may be seduced, which would forbid her to a priest. The flags are as before. The seduction of a minor counts as rape, and rape does not forbid a wife to an Israelite husband. -/
namespace Talmud.SeducedMinorAndTheCommonPriest
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "לעולם", "בכהן", "הדיוט", "וחיישינן", "שמא", "תתפתה", "עליו", "א\"ה", "ישראל", "נמי", "פתויי", "קטנה", "אונס", "הוא", "ואונס", "בישראל", "מישרא", "שרי"]

abbrev forbidsHer (priest _seduced : Bool) : Bool := priest

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["וחיישינן", "שמא", "תתפתה", "עליו"]) ∧
    (forbidsHer true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 4 = ["ואונס", "בישראל", "מישרא", "שרי"]) ∧
    (forbidsHer false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SeducedMinorAndTheCommonPriest
