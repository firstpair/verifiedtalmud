import VerifiedTalmud.Catalog
/-! 33b:8. The flag marks Rabbi Meir’s view. Reish Lakish assigns the mishna to Rabbi Meir, who says one is both flogged and pays, two penalties rather than one. If the mishna follows Rabbi Meir, the fine should apply even to his daughter, whom the mishna excludes. -/
namespace Talmud.FloggedAndPaysForHisSister
open Catalog

def words : List String := ["ריש", "לקיש", "אמר", "הא", "מני", "רבי", "מאיר", "היא", "דאמר", "לוקה", "ומשלם", "אי", "רבי", "מאיר", "אפי'", "בתו", "נמי"]

abbrev penalties (meir : Bool) : Nat := if meir then 2 else 1
abbrev finedForDaughter (meir : Bool) : Bool := meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-meir» then decide ((words.drop 5).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 8 = ["הא", "מני", "רבי", "מאיר", "היא", "דאמר", "לוקה", "ומשלם"]) ∧
    (penalties true = 2 ∧ penalties false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 3 = ["אי", "רבי", "מאיר"]) ∧
    (finedForDaughter true = true ∧ penalties true > penalties false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FloggedAndPaysForHisSister
