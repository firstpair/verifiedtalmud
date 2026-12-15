import VerifiedTalmud.Catalog
/-! 8a:10–12. The flags mark a store of drink (wine, not oil, which is fixed before the meal) and supplying from it during the meal. Only a wine store one draws from mid-meal needs searching. With the same flags, beer in Babylonia counts as a store of drink like wine in Eretz Yisrael: if one draws from it during the meal it needs searching. -/
namespace Talmud.BeerStoresInBabyloniaLikeWine
open Catalog

def paragraph10 : List String := ["ואוצרות", "יין", "אין", "צריך", "בדיקה", "והתניא", "אוצרות", "יין", "צריך", "בדיקה", "אוצרות", "שמן", "אין", "צריך", "בדיקה", "הכא", "במאי", "עסקינן", "במסתפק", "אי", "הכי", "שמן", "נמי"]
def paragraph11 : List String := ["שמן", "יש", "קבע", "לאכילה", "יין", "אין", "קבע", "לשתיה"]
def paragraph12 : List String := ["תני", "רבי", "חייא", "עשו", "אוצרות", "שכר", "בבבל", "כאוצרות", "יין", "בארץ", "ישראל", "במסתפק"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev needsSearch (drinkStore suppliesDuringMeal : Bool) := drinkStore && suppliesDuringMeal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 32).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 15).take 4 = ["הכא", "במאי", "עסקינן", "במסתפק"]) ∧
    (needsSearch true true = true ∧ needsSearch false s = false ∧ needsSearch w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 34).take 9 = ["עשו", "אוצרות", "שכר", "בבבל", "כאוצרות", "יין", "בארץ", "ישראל", "במסתפק"]) ∧
    (needsSearch true true = true ∧ needsSearch b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BeerStoresInBabyloniaLikeWine
