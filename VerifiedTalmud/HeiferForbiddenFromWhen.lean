import VerifiedTalmud.Catalog
/-! 24b:17–18. The first flag selects the view that the prohibition begins after the neck is broken, which the paragraph attributes to Rava. The other view, attributed to Rav Hamnuna, makes it forbidden while alive; he is left unnamed because several sages share that name. On Rava’s view the status follows the act of breaking alone. On the other view it depends on an earlier designation, and the paragraph asks which. -/
namespace Talmud.HeiferForbiddenFromWhen
open Catalog

def paragraph17 : List String := ["אשם", "ודאי", "אינו", "כן", "כו':", "איתמר", "עגלה", "ערופה", "אימתי", "נאסרת", "רב", "המנונא", "אמר", "מחיים", "רבא", "אמר", "לאחר", "עריפה"]
def paragraph18 : List String := ["בשלמא", "לרבא", "מעידנא", "דאיתעביד", "בה", "מעשה", "אלא", "לרב", "המנונא", "מאימתי"]

def words : List String := paragraph17 ++ paragraph18
abbrev forbiddenNow (afterBreakingView broken designated : Bool) := if afterBreakingView then broken else designated

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 4 = ["רבא", "אמר", "לאחר", "עריפה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["עגלה", "ערופה", "אימתי", "נאסרת"]) ∧
    (forbiddenNow true false d = false ∧ forbiddenNow true true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 6 = ["בשלמא", "לרבא", "מעידנא", "דאיתעביד", "בה", "מעשה"]) ∧
    (forbiddenNow true b d = b ∧ forbiddenNow false b d = d) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

end Talmud.HeiferForbiddenFromWhen
