import VerifiedTalmud.Catalog
/-! 45a:10. Step 0 is the source of the statement and step 1 its hearer: the Sages reported before Rabbi Yoḥanan what Rabbi Yonatan had said. Rabbi Yonatan here is the Babylonian Amora, as the English says; the catalog entry rabbi-yonatan covers him. He praised the source, not himself: the Babylonian who explained the ruling as he did is a different person from the one who heard it. -/
namespace Talmud.BabylonianFriendsExplainTheCrack
open Catalog

def words : List String := ["אמרוה", "קמיה", "דרבי", "יוחנן", "משמיה", "דרבי", "יונתן", "הכי", "אמר", "להו", "ידעין", "חברין", "בבלאי", "לפרושי", "כי", "האי", "טעמא"]

abbrev chain (step : Nat) : Person := if step = 0 then «rabbi-yonatan» else «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["קמיה", "דרבי", "יוחנן"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 4).take 3 = ["משמיה", "דרבי", "יונתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 0).take 7 = ["אמרוה", "קמיה", "דרבי", "יוחנן", "משמיה", "דרבי", "יונתן"]) ∧
    (chain 0 = «rabbi-yonatan» ∧ chain 1 = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 10).take 4 = ["ידעין", "חברין", "בבלאי", "לפרושי"]) ∧
    (chain 0 ≠ chain 1 ∧ chain 2 = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BabylonianFriendsExplainTheCrack
