import VerifiedTalmud.Catalog
/-! 9b:14. The first flag says the act causes distress now, the second that it brings joy later. Under this reasoning a distressing act is permitted when it brings joy later. The function gives whose view is challenged: Rabbi Yehuda, the Tanna rabbi-yehudah-b-ilai. -/
namespace Talmud.RabbiYehudaOnDistressBeforeJoy
open Catalog

def words : List String := ["ומי", "אית", "ליה", "לרבי", "יהודה", "האי", "סברא", "והתנן"]

abbrev permittedNow (distressNow joyLater : Bool) : Bool := !distressNow || joyLater
abbrev questioned (reasoning : Bool) : Option Person := if reasoning then some «rabbi-yehudah-b-ilai» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 2 = ["האי", "סברא"]) ∧
    (permittedNow true j = j ∧ permittedNow false j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["ומי", "אית", "ליה", "לרבי", "יהודה"]) ∧
    (questioned true = some «rabbi-yehudah-b-ilai» ∧ questioned false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiYehudaOnDistressBeforeJoy
