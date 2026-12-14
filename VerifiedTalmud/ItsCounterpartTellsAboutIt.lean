import VerifiedTalmud.Catalog
/-! 31a:5–6. Abaye: each clause tells about its counterpart; grazing anywhere is not lost, running anywhere is lost. The flags mark running and a vineyard; the place does not matter. Rava: then the mishna should teach the lenient case and let the stricter follow a fortiori: running on the path is lost, so all the more in the vineyards. -/
namespace Talmud.ItsCounterpartTellsAboutIt
open Catalog

def paragraph5 : List String := ["אמר", "אביי", "(איוב", "לו,", "לג)", "יגיד", "עליו", "ריעו", "תנא", "רועה", "בדרך", "דלא", "הויא", "אבידה", "והוא", "הדין", "לרועה", "בין", "הכרמים", "תנא", "רצה", "בין", "הכרמים", "דהויא", "אבידה", "והוא", "הדין", "לרצה", "בדרך"]
def paragraph6 : List String := ["א\"ל", "רבא", "אי", "יגיד", "עליו", "ריעו", "ליתני", "קילתא", "וכ\"ש", "חמירתא", "ליתני", "רצה", "בדרך", "דהויא", "אבידה", "וכ\"ש", "רצה", "בין", "הכרמים", "ולתני", "רועה", "בין", "הכרמים", "דלא", "הויא", "אבידה", "וכ\"ש", "רועה", "בדרך"]

def words : List String := paragraph5 ++ paragraph6
abbrev lost (running vineyard : Bool) : Bool := running

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 29).take 2 = ["א\"ל", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["יגיד", "עליו", "ריעו", "תנא", "רועה", "בדרך"]) ∧
    (lost r true = lost r false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 4 = ["ליתני", "קילתא", "וכ\"ש", "חמירתא"]) ∧
    (lost true false = true ∧ lost true true = true ∧ lost false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItsCounterpartTellsAboutIt
