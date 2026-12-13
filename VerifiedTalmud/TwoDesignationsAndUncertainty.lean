import VerifiedTalmud.Catalog
/-! 20a:1. In Rabbi Shimon Shezuri’s account, both positions require an offering exactly when the alternatives fall under one designation. Moving from one designation to two changes Rabbi Yehoshua’s decision alone. Rabbi Eliezer continues to require the offering. -/
namespace Talmud.TwoDesignationsAndUncertainty
open Catalog

def words : List String := ["מתיב", "רב", "אושעיא", "רבי", "שמעון", "שזורי", "ורבי", "שמעון", "אומרים", "לא", "נחלקו", "על", "דבר", "שהוא", "משם", "אחד", "שהוא", "חייב", "אלא", "על", "דבר", "שהוא", "משום", "שני", "שמות", "שרבי", "אליעזר", "מחייב", "חטאת", "ורבי", "יהושע", "פוטר"]

def liable (eliezer twoNames : Bool) := eliezer || !twoNames

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 3).take 3 = ["רבי", "שמעון", "שזורי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 25).take 2 = ["שרבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 29).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 9 = ["לא", "נחלקו", "על", "דבר", "שהוא", "משם", "אחד", "שהוא", "חייב"] ∧
     (words.drop 23).take 9 = ["שני", "שמות", "שרבי", "אליעזר", "מחייב", "חטאת", "ורבי", "יהושע", "פוטר"]) ∧
    ((liable true t = true ∧ liable false t = true) ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 18).take 14 = ["אלא", "על", "דבר", "שהוא", "משום", "שני", "שמות", "שרבי", "אליעזר", "מחייב", "חטאת", "ורבי", "יהושע", "פוטר"]) ∧
    (liable e true ≠ liable e false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TwoDesignationsAndUncertainty
