import VerifiedTalmud.Catalog
/-! 22b:21. Rabbi Yoḥanan speaks in the name of an earlier sage, so the chain has two links, with Rabbi Yoḥanan last. The statement about every Torah scholar originates with Rabbi Shimon ben Yehotzadak, the first link of the chain. -/
namespace Talmud.YochananInTheNameOfBenYehotzadak
open Catalog

def words : List String := ["ואמר", "רבי", "יוחנן", "משום", "ר'", "שמעון", "בן", "יהוצדק", "כל", "תלמיד", "חכם"]

abbrev chain : List Person := [«rabbi-shimon-b-yehotsadak», «rabbi-yochanan-b-napacha»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 5).take 3 = ["שמעון", "בן", "יהוצדק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 0).take 4 = ["ואמר", "רבי", "יוחנן", "משום"]) ∧
    (chain.length = 2 ∧ chain.getLast? = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 5).take 6 = ["שמעון", "בן", "יהוצדק", "כל", "תלמיד", "חכם"]) ∧
    (chain.head? = some «rabbi-shimon-b-yehotsadak») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YochananInTheNameOfBenYehotzadak
