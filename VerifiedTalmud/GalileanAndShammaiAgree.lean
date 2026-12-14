import VerifiedTalmud.Catalog
/-! 75a:3. Authority 0 is Rabbi Yosei HaGelili, 1 Beit Shammai, 2 the Rabbis. Both of the first hold that a live animal can contract the impurity of food. The two named authorities hold that a live animal can contract the impurity of food; the Rabbis do not. -/
namespace Talmud.GalileanAndShammaiAgree
open Catalog

def words : List String := ["ואזדא", "רבי", "יוחנן", "לטעמיה", "דאמר", "רבי", "יוחנן", "רבי", "יוסי", "הגלילי", "וב\"ש", "אמרו", "דבר", "אחד"]

abbrev liveAnimalFoodImpurity (authority : Nat) : Bool := decide (authority ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 4 = ["דאמר", "רבי", "יוחנן", "רבי"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 7).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 11).take 3 = ["אמרו", "דבר", "אחד"]) ∧
    (liveAnimalFoodImpurity 0 = liveAnimalFoodImpurity 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 4 = ["ואזדא", "רבי", "יוחנן", "לטעמיה"]) ∧
    (liveAnimalFoodImpurity 0 = true ∧ liveAnimalFoodImpurity 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GalileanAndShammaiAgree
