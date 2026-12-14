import VerifiedTalmud.Catalog
/-! 16b:9. A true flag selects Rav. Rabbi Zeira reports that Rav Yehuda did not know which of the two he heard it from. The ruling itself is the same under either source. -/
namespace Talmud.ZeiraUncertainSource
open Catalog

def words : List String := ["א\"ר", "זירא", "כי", "הוינן", "בי", "רב", "יהודה", "אמר", "לן", "גמירו", "מינאי", "הא", "מילתא", "דמגברא", "רבה", "שמיע", "לי", "ולא", "ידענא", "אי", "מרב", "אי", "משמואל", "חיה", "גסה", "הרי", "היא", "כבהמה", "דקה", "לפירכוס"]

abbrev source (fromRav : Bool) : Person := if fromRav then «rav» else «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זירא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 20).take 1 = ["מרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 1 = ["משמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 6 = ["ולא", "ידענא", "אי", "מרב", "אי", "משמואל"]) ∧
    (source a = «rav» ∨ source a = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 7 = ["חיה", "גסה", "הרי", "היא", "כבהמה", "דקה", "לפירכוס"]) ∧
    (source a = source b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ZeiraUncertainSource
