import VerifiedTalmud.Catalog
/-! 61b:3. Tasks: 0 serving his father, 1 serving his son, 2 straw for his horse, 3 straw for his cattle, 4 spinning flax. He compels only straw for his cattle among the first four. Rabbi Yehuda (bar Il’ai, the Tanna of the baraita) adds that she is not compelled to work flax, which harms the mouth; the anonymous view is taken to compel it. -/
namespace Talmud.FlaxSpinningAndRabbiYehuda
open Catalog

def words : List String := ["ועושה", "בצמר:", "בצמר", "אין", "בפשתים", "לא", "מתני'", "מני", "ר'", "יהודה", "היא", "דתניא", "אינו", "כופה", "לא", "לעמוד", "לפני", "אביו", "ולא", "לעמוד", "לפני", "בנו", "ולא", "ליתן", "תבן", "לפני", "בהמתו", "אבל", "כופה", "ליתן", "תבן", "לפני", "בקרו", "רבי", "יהודה", "אומר", "אף", "אינו", "כופה", "לעשות", "בפשתן", "מפני", "שפשתן", "מסריח", "את", "הפה", "ומשרבט", "את", "השפתים", "והני", "מילי", "בכיתנא", "רומאה:"]

abbrev compelled (task : Nat) (yehudaView : Bool) : Bool := task == 3 || (task == 4 && !yehudaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 21 = ["אינו", "כופה", "לא", "לעמוד", "לפני", "אביו", "ולא", "לעמוד", "לפני", "בנו", "ולא", "ליתן", "תבן", "לפני", "בהמתו", "אבל", "כופה", "ליתן", "תבן", "לפני", "בקרו"]) ∧
    (compelled 0 y = false ∧ compelled 1 y = false ∧ compelled 2 y = false ∧ compelled 3 y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (z : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 5 = ["אף", "אינו", "כופה", "לעשות", "בפשתן"]) ∧
    (compelled 4 true = false ∧ compelled 4 false = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.FlaxSpinningAndRabbiYehuda
