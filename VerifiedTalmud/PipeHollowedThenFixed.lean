import VerifiedTalmud.Catalog
/-! 67a:3–4. The flag says whether hollowed first. Does not disqualify. -/
namespace Talmud.PipeHollowedThenFixed
open Catalog

def paragraph3 : List String := ["ושינוי", "השם", "שאינו", "חוזר", "לברייתו", "מי", "הוי", "שינוי", "והרי", "צינור", "דמעיקרא", "קציצתא", "והשתא", "צינורא", "ותניא", "צינור", "שחקקו", "ולבסוף", "קבעו", "פוסל", "את", "המקוה"]
def paragraph4 : List String := ["קבעו", "ולבסוף", "חקקו", "אינו", "פוסל", "את", "המקוה"]

def words : List String := paragraph3 ++ paragraph4
abbrev disqualifies4297 (hollowedFirst : Bool) : Bool := hollowedFirst

theorem textualCase  :
    ((words.drop 15).take 7 = ["צינור", "שחקקו", "ולבסוף", "קבעו", "פוסל", "את", "המקוה"]) ∧
    (disqualifies4297 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 7 = ["קבעו", "ולבסוף", "חקקו", "אינו", "פוסל", "את", "המקוה"]) ∧
    (disqualifies4297 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PipeHollowedThenFixed
