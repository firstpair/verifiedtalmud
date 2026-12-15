import VerifiedTalmud.Catalog
/-! 36b:13. Rabbi Yosei, the Tanna, who asks how the bailee could do business with another’s cow. Rav Shmuel bar Yehuda reminded Rav Yehuda that he had reported in Shmuel’s name that Rabbi Yosei disagreed with the first tanna. -/
namespace Talmud.ShmuelOnRabbiYoseisCow
open Catalog

def words : List String := ["אמר", "רבי", "יוסי", "כיצד", "הלה", "עושה", "סחורה", "בפרתו", "כו':", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יוסי", "אמר", "ליה", "רב", "שמואל", "בר", "יהודה", "לרב", "יהודה", "אמרת", "לן", "משמיה", "דשמואל", "חלוק", "היה", "רבי", "יוסי"]

abbrev halakhaFollows (p : Person) : Bool := decide (p = «rabbi-yose-b-chalafta»)
abbrev saidTo (a b : Person) : Bool := decide (a = «rav-shmuel-b-yehudah») && decide (b = «rav-yehudah-b-yechezkel»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["רבי", "יוסי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["שמואל"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 19).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 9).take 8 = ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יוסי"]) ∧
    (halakhaFollows «rabbi-yose-b-chalafta» = true ∧ ∀ p : Person, halakhaFollows p = true → p = «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 17).take 8 = ["אמר", "ליה", "רב", "שמואל", "בר", "יהודה", "לרב", "יהודה"]) ∧
    (saidTo «rav-shmuel-b-yehudah» «rav-yehudah-b-yechezkel» = true ∧ saidTo «rav-yehudah-b-yechezkel» «rav-shmuel-b-yehudah» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelOnRabbiYoseisCow
