import VerifiedTalmud.Catalog
/-! 55a:17–18. The flags mark that the person sinned and that he dies. There is no death without sin. The speaker, written רב אמי, is left unnamed: the catalog’s Rav Ami entries do not settle him. The flags mark that the soul sinned and that the father sinned. The soul that sins dies; the son does not bear the father’s sin. -/
namespace Talmud.NoDeathWithoutSin
open Catalog

def paragraph17 : List String := ["אמר", "רב", "אמי", "אין", "מיתה", "בלא", "חטא", "ואין", "יסורין", "בלא", "עון"]
def paragraph18 : List String := ["אין", "מיתה", "בלא", "חטא", "דכתיב", "(יחזקאל", "יח,", "כ)", "הנפש", "החוטאת", "היא", "תמות", "בן", "לא", "ישא", "בעון", "האב", "ואב", "לא", "ישא", "בעון", "הבן", "צדקת", "הצדיק", "עליו", "תהיה", "ורשעת", "הרשע", "עליו", "תהיה", "וגו'", "אין", "יסורין", "בלא", "עון", "דכתיב", "(תהלים", "פט,", "לג)", "ופקדתי", "בשבט", "פשעם", "ובנגעים", "עונם"]

def words : List String := paragraph17 ++ paragraph18
abbrev deathFollows (sinned dies : Bool) : Bool := !dies || sinned
abbrev soulDies (sinned fathersSin : Bool) : Bool := sinned

theorem textualCase (s : Bool) :
    ((words.drop 3).take 8 = ["אין", "מיתה", "בלא", "חטא", "ואין", "יסורין", "בלא", "עון"]) ∧
    (deathFollows s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 19).take 4 = ["הנפש", "החוטאת", "היא", "תמות"]) ∧
    (soulDies s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NoDeathWithoutSin
