import VerifiedTalmud.Catalog
/-! 110a:6. The danger of pairs is modeled as applying to an even number of cups below ten. The Sages would not have instituted ten cups in a house of mourning if ten were dangerous, but eight remain subject to pairs. -/
namespace Talmud.TenCupsAndPairs
open Catalog

def words : List String := ["אמר", "עולא", "עשרה", "כוסות", "אין", "בהם", "משום", "זוגות", "עולא", "לטעמיה", "דאמר", "עולא", "ואמרי", "לה", "במתניתא", "תנא", "עשרה", "כוסות", "תיקנו", "חכמים", "בבית", "האבל", "ואי", "ס\"ד", "עשרה", "כוסות", "יש", "בהן", "משום", "זוגות", "היכי", "קיימי", "רבנן", "ותקנו", "מילתא", "דאתי", "לידי", "סכנה", "אבל", "תמניא", "יש", "בהן", "משום", "זוגות"]

abbrev pairsDanger (cups : Nat) : Bool := cups % 2 == 0 && cups < 10

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 4 = ["אמר", "עולא", "עשרה", "כוסות"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 2).take 6 = ["עשרה", "כוסות", "אין", "בהם", "משום", "זוגות"]) ∧
    (pairsDanger 10 = false ∧ pairsDanger 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 38).take 6 = ["אבל", "תמניא", "יש", "בהן", "משום", "זוגות"]) ∧
    (pairsDanger 8 = true ∧ pairsDanger 9 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenCupsAndPairs
