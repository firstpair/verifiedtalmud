import VerifiedTalmud.Catalog
/-! 19a:5–7. The flags mark that we follow Rabbi Meir and that the High Priest is recognizable as he walks. Then he may go out after the bier, for the verse means he may not leave his sanctity. The flags mark that the High Priest is bitter with grief and that he might then touch the dead. Rabbi Yehuda forbids it when both are feared. He is the Tanna Rabbi Yehuda bar Ilai. -/
namespace Talmud.HighPriestFollowingTheBier
open Catalog

def paragraph5 : List String := ["ויוצא", "עד", "פתח", "כו':", "שפיר", "קאמר", "ר'", "יהודה"]
def paragraph6 : List String := ["אמר", "לך", "רבי", "מאיר", "אי", "הכי", "לביתו", "נמי", "לא", "אלא", "ה\"ק", "מן", "המקדש", "לא", "יצא", "מקדושתו", "לא", "יצא", "וכיון", "דאית", "ליה", "הכירא", "לא", "אתי", "למינגע"]
def paragraph7 : List String := ["ורבי", "יהודה", "אגב", "מרריה", "דילמא", "מקרי", "ואתי", "ונגע:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mayFollowBier (meirView recognizable : Bool) : Bool := meirView && recognizable
abbrev yehudaForbids (bitter mightTouch : Bool) : Bool := bitter && mightTouch

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 10).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (m r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 3 = ["מקדושתו", "לא", "יצא"]) ∧
    (mayFollowBier m r = true ↔ m = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem consequence (b t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 35).take 5 = ["אגב", "מרריה", "דילמא", "מקרי", "ואתי"]) ∧
    (yehudaForbids b t = true ↔ b = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases t <;> decide

end Talmud.HighPriestFollowingTheBier
