import VerifiedTalmud.Catalog
/-! 29a:12–13. The first flag marks the view that consecrated food may be redeemed to feed dogs, the second permission to benefit from leaven, on Rabbi Yosei HaGelili’s view. He holds that consecrated food may not be redeemed for dogs, so it has no value to misuse. -/
namespace Talmud.RedeemingConsecratedFoodForDogs
open Catalog

def paragraph12 : List String := ["רב", "יוסף", "אמר", "בפודין", "את", "הקדשים", "להאכילן", "לכלבים", "קמיפלגי"]
def paragraph13 : List String := ["מאן", "דאמר", "מעל", "קסבר", "פודין", "את", "הקדשים", "להאכילן", "לכלבים", "ומאן", "דאמר", "לא", "מעל", "קסבר", "אין", "פודין"]

def words : List String := paragraph12 ++ paragraph13
abbrev misused (redeemForDogs benefitAllowed : Bool) : Bool := redeemForDogs && benefitAllowed

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["רב", "יוסף", "אמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 6 = ["בפודין", "את", "הקדשים", "להאכילן", "לכלבים", "קמיפלגי"]) ∧
    (misused r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 18).take 7 = ["ומאן", "דאמר", "לא", "מעל", "קסבר", "אין", "פודין"]) ∧
    (misused false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedeemingConsecratedFoodForDogs
