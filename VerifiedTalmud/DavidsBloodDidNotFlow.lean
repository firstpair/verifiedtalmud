import VerifiedTalmud.Catalog
/-! 107a:10. The first flag marks torn flesh, the second blood already drained, which in the continuation is from shame. David says no blood would flow. He reads dammu as “my blood”: they tore, and there was no blood, because it was already drained. -/
namespace Talmud.DavidsBloodDidNotFlow
open Catalog

def words : List String := ["דרש", "רבא", "מאי", "דכתיב", "(תהלים", "לה,", "טו)", "ובצלעי", "שמחו", "ונאספו", "נאספו", "עלי", "נכים", "[ולא", "ידעתי]", "קרעו", "ולא", "דמו", "אמר", "דוד", "לפני", "הקב\"ה", "רבש\"ע", "גלוי", "וידוע", "לפניך", "שאם", "היו", "קורעין", "בשרי", "לא", "היה", "דמי", "שותת"]

abbrev bloodFlows (torn drained : Bool) : Bool := torn && !drained

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["דרש", "רבא", "מאי"]) else
  if p = «king-david» then decide ((words.drop 18).take 3 = ["אמר", "דוד", "לפני"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 26).take 8 = ["שאם", "היו", "קורעין", "בשרי", "לא", "היה", "דמי", "שותת"]) ∧
    (bloodFlows t true = false ∧ bloodFlows true false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 15).take 3 = ["קרעו", "ולא", "דמו"]) ∧
    (bloodFlows true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DavidsBloodDidNotFlow
