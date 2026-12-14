import VerifiedTalmud.Catalog
/-! 22a:3. The question offers Rabbi Meir or Rabbi Yehuda, and the answer names Rabbi Meir. Rabbi Meir says thirty days. The sixty days of Rabbi Yehuda come from the baraita and not from the cited words. -/
namespace Talmud.ThirtyDaysLikeMeir
open Catalog

def words : List String := ["כרבי", "מאיר", "או", "כרבי", "יהודה", "אמר", "ליה", "כרבי", "מאיר", "והא", "רבי", "מאיר", "שלשים", "קאמר"]

abbrev chosen (p : Person) : Bool := if p = «rabbi-meir» then true else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 3 = ["כרבי", "מאיר", "או"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 3 = ["כרבי", "יהודה", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 4 = ["אמר", "ליה", "כרבי", "מאיר"]) ∧
    (chosen «rabbi-meir» = true ∧ chosen «rabbi-yehudah-b-ilai» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m y : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 5 = ["והא", "רבי", "מאיר", "שלשים", "קאמר"]) ∧
    (m = 30 → y = 60 → m < y ∧ y = 2 * m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirtyDaysLikeMeir
