import VerifiedTalmud.Catalog
/-! 93a:6. The number counts cubits from the head of the intestine. The fat within the first cubit, the part that needs scraping. -/
namespace Talmud.HeadOfTheIntestine
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "ריש", "מעיא", "באמתא", "בעי", "גרירה", "וזהו", "חלב", "שעל", "הדקין"]

abbrev needsScraping (cubits : Nat) : Bool := cubits ≤ 1
abbrev smallIntestineFat (cubits : Nat) : Bool := needsScraping cubits

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 5 = ["רב", "יהודה", "אמר", "שמואל", "ריש"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 4 = ["אמר", "שמואל", "ריש", "מעיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 5 = ["ריש", "מעיא", "באמתא", "בעי", "גרירה"]) ∧
    (needsScraping 1 = true ∧ needsScraping 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 4 = ["וזהו", "חלב", "שעל", "הדקין"]) ∧
    (smallIntestineFat 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeadOfTheIntestine
