import VerifiedTalmud.Catalog
/-! 55a:5–6. The first flag marks Judea, the second the hours before midday. In Judea they worked until midday; in the Galilee they did not work at all. Kind 1 is a custom, kind 2 a prohibition. The chapter opens with a custom and ends with a prohibition, and the two differ. -/
namespace Talmud.LaborOnPassoverEveInJudeaAndGalilee
open Catalog

def paragraph5 : List String := ["מתני׳", "וחכמים", "אומרים", "ביהודה", "היו", "עושין", "מלאכה", "בערבי", "פסחים", "עד", "חצות", "ובגליל", "לא", "היו", "עושין", "כל", "עיקר", "הלילה", "ב\"ש", "אוסרים", "וב\"ה", "מתירין", "עד", "הנץ", "החמה:"]
def paragraph6 : List String := ["גמ׳", "מעיקרא", "תנא", "מנהגא", "ולבסוף", "תנא", "איסורא"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayWork (judea beforeMidday : Bool) : Bool := judea && beforeMidday
abbrev ruleKind (custom : Bool) (prohibition : Bool) : Nat := if prohibition then 2 else if custom then 1 else 0

theorem textualCase (b : Bool) :
    ((words.drop 3).take 8 = ["ביהודה", "היו", "עושין", "מלאכה", "בערבי", "פסחים", "עד", "חצות"]) ∧
    (mayWork false b = false ∧ mayWork true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 26).take 6 = ["מעיקרא", "תנא", "מנהגא", "ולבסוף", "תנא", "איסורא"]) ∧
    (ruleKind true false = 1 ∧ ruleKind true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaborOnPassoverEveInJudeaAndGalilee
