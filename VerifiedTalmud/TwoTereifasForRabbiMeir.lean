import VerifiedTalmud.Catalog
/-! 70a:10–12. The flag marks Rabbi Meir’s view. He uses both to exclude: slaughter inside the courtyard and the non-kosher bird. Rabbi Yehuda uses one mention to make the slaughtered tereifa bird impure, so only one remains to exclude. -/
namespace Talmud.TwoTereifasForRabbiMeir
open Catalog

def paragraph10 : List String := ["ור\"מ", "האי", "טריפה", "מאי", "עביד", "ליה", "מיבעי", "ליה", "למעוטי", "שחיטה", "שהיא", "לפנים"]
def paragraph11 : List String := ["ורבי", "יהודה", "טריפה", "אחרינא", "כתיב"]
def paragraph12 : List String := ["ורבי", "מאיר", "חד", "למעוטי", "שחיטה", "שהיא", "לפנים", "וחד", "למעוטי", "עוף", "טמא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev exclusions (meir : Bool) : Nat := if meir then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["ור\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 9 = ["חד", "למעוטי", "שחיטה", "שהיא", "לפנים", "וחד", "למעוטי", "עוף", "טמא"]) ∧
    (exclusions true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 3 = ["טריפה", "אחרינא", "כתיב"]) ∧
    (exclusions false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoTereifasForRabbiMeir
