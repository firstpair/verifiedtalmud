import VerifiedTalmud.Catalog
import VerifiedTalmud.DavidsNameAndTheYoke
/-! 5a:3. Avodah Zarah 5a and Moed Katan 16b preserve the same twenty-seven words after their different introductions, from Shmuel bar Naḥmani through the interpretation of David son of Jesse. The earlier proof about David in Moed Katan gives the same repeated four-word designation and distinct endings for the shifted positions in Avodah Zarah. -/
namespace Talmud.DavidSonOfJesseParallel
open Catalog

def words : List String := ["והיינו", "דרבי", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "מאי", "דכתיב", "(שמואל", "ב", "כג,", "א)", "נאם", "דוד", "בן", "ישי", "ונאם", "הגבר", "הוקם", "על", "נאם", "דוד", "בן", "ישי", "שהקים", "עולה", "של", "תשובה"]

def parallelText := DavidsNameAndTheYoke.words
def body := words.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 2).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 6).take 1 = ["יונתן"]) else
  if p = «king-david» then decide ((words.drop 14).take 1 = ["דוד"]) else
  if p = «jesse» then decide ((words.drop 16).take 1 = ["ישי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «king-david» = true ∧
     inPassage «jesse» = true ∧
     (words.drop 13).take 8 = ["נאם", "דוד", "בן", "ישי", "ונאם", "הגבר", "הוקם", "על"] ∧
     (words.drop 21).take 8 = ["נאם", "דוד", "בן", "ישי", "שהקים", "עולה", "של", "תשובה"]) ∧
    (body = parallelText.drop 1 ∧ body.length = 27 ∧ words.take 2 ≠ parallelText.take 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «king-david» = true ∧
     inPassage «jesse» = true ∧
     (words.drop 2).take 5 = ["שמואל", "בר", "נחמני", "א\"ר", "יונתן"] ∧
     (words.drop 21).take 8 = ["נאם", "דוד", "בן", "ישי", "שהקים", "עולה", "של", "תשובה"]) ∧
    ((words.drop 13).take 4 = (words.drop 21).take 4 ∧ (words.drop 17).take 4 ≠ (words.drop 25).take 4) := by
  refine ⟨by decide, ?_⟩
  exact DavidsNameAndTheYoke.textualCase.2

end Talmud.DavidSonOfJesseParallel
