import VerifiedTalmud.Catalog
/-! 5b:18. The account continues on 6a. His explanations associate Hammath with hot springs and Chinnereth with sweet fruit. Rabbi Yoḥanan reports consulting the elders. His Tzippori identification differs from the Tiberias identification urged by Rava on 6a. -/
namespace Talmud.YohanansChildhoodIdentifications
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "כי", "הוינא", "טליא", "אמינא", "מלתא", "דשאילנא", "לסבייא"]

abbrev city201 (name : String) := if name = "Hammath" then some "Tiberias" else if name = "Rakkath" then some "Tzippori" else if name = "Chinnereth" then some "Ginosar" else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["אמר", "רבי", "יוחנן", "כי", "הוינא", "טליא"]) ∧
    (city201 "Hammath" = some "Tiberias" ∧ city201 "Chinnereth" = some "Ginosar") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["אמינא", "מלתא", "דשאילנא", "לסבייא"]) ∧
    (city201 "Rakkath" = some "Tzippori" ∧ city201 "Rakkath" ≠ some "Tiberias") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohanansChildhoodIdentifications
