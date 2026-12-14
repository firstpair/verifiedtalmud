import VerifiedTalmud.Catalog
/-! 69a:16–17. The flags mark whether Rabbi Yehuda accepts retroactive clarification (breira) in this mishna and elsewhere. Unreversed, he holds it here but not elsewhere. The mishna has Rabbi Yehuda accept breira, while elsewhere he rejects it; reversed, he rejects it in both. -/
namespace Talmud.ReversingRabbiYehudaAndRabbiDosa
open Catalog

def paragraph16 : List String := ["איפוך", "דר'", "יהודה", "לר'", "דוסא", "ורבי", "דוסא", "לרבי", "יהודה", "אמאי", "אפכת", "מתניתא", "אפכה", "לרבי", "יוחנן", "ואימא", "צנועין", "ורבי", "יהודה", "אמרו", "דבר", "אחד"]
def paragraph17 : List String := ["אמרי", "לא", "סגיא", "דלא", "מתהפכת", "מתניתא", "דבהא", "מתניתין", "קתני", "דאית", "ליה", "לרבי", "יהודה", "ברירה", "ושמעינן", "ליה", "לרבי", "יהודה", "בעלמא", "דלית", "ליה", "ברירה", "דתנן"]

def words : List String := paragraph16 ++ paragraph17
abbrev consistent (breiraHere breiraElsewhere : Bool) : Bool := breiraHere == breiraElsewhere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["לרבי", "יהודה"]) else
  if p = «rabbi-dosa» then decide ((words.drop 5).take 2 = ["ורבי", "דוסא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-dosa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 3 = ["אמאי", "אפכת", "מתניתא"]) ∧
    (consistent true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-dosa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 5 = ["דאית", "ליה", "לרבי", "יהודה", "ברירה"]) ∧
    (consistent false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReversingRabbiYehudaAndRabbiDosa
