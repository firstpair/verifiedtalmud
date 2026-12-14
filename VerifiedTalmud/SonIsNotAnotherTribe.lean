import VerifiedTalmud.Catalog
/-! 113a:5. The first flag marks a passage to another tribe, the second that it passes through her son. The husband, since tribes cleave through marriage. -/
namespace Talmud.SonIsNotAnotherTribe
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "אמר", "קרא", "ידבקו", "מטות", "רב", "אשי", "אמר", "אמר", "קרא", "ממטה", "למטה", "אחר", "ובן", "לאו", "אחר", "הוא"]

abbrev forbiddenTransfer (toAnotherTribe viaSon : Bool) := toAnotherTribe && !viaSon

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 4 = ["ובן", "לאו", "אחר", "הוא"]) ∧
    (forbiddenTransfer t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 2 = ["ידבקו", "מטות"]) ∧
    (forbiddenTransfer true false = true ∧ forbiddenTransfer false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonIsNotAnotherTribe
