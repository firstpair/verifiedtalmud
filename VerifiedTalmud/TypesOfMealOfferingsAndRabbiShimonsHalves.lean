import VerifiedTalmud.Catalog
/-! 105a:15–17. The full baraita: “meal offerings of a type” obliges two offerings of one kind, “types of meal offerings” two offerings of two kinds. The flag marks the plural “types”; the model counts the kinds. The Gemara suggests the baraita follows Rabbi Shimon (shimon-bar-yochai, the tanna of the baraitot), who allows one offering brought half as loaves and half as wafers, so “types” could mean one offering with two kinds. The flag marks such a mixed offering. -/
namespace Talmud.TypesOfMealOfferingsAndRabbiShimonsHalves
open Catalog

def paragraph15 : List String := ["והא", "לא", "תני", "הכי", "מין", "מנחות", "עלי", "מביא", "שתי", "מנחות", "ממין", "אחד", "מיני", "מנחות", "עלי", "מביא", "שתי", "מנחות", "משני", "מינין", "הא", "מיני", "מנחה", "חדא"]
def paragraph16 : List String := ["דלמא", "הא", "מני", "רבי", "שמעון", "היא", "דאמר", "מחצה", "חלות", "ומחצה", "רקיקין", "יביא", "ומאי", "מיני", "מנחה", "מנחה", "דאית", "בה", "תרי", "מיני"]
def paragraph17 : List String := ["אבל", "רבנן", "דאמרי", "מחצה", "חלות", "ומחצה", "רקיקין", "לא", "יביא", "מביא", "שתי", "מנחות", "משני", "מינין:"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev kinds (typesPlural : Bool) : Nat := if typesPlural then 2 else 1
abbrev halvesInOne (p : Person) (loavesAndWafers : Bool) : Bool := decide (p = «shimon-bar-yochai») && loavesAndWafers

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 27).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 8 = ["מיני", "מנחות", "עלי", "מביא", "שתי", "מנחות", "משני", "מינין"]) ∧
    (kinds true = 2 ∧ kinds false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 9 = ["רבי", "שמעון", "היא", "דאמר", "מחצה", "חלות", "ומחצה", "רקיקין", "יביא"]) ∧
    (halvesInOne «shimon-bar-yochai» h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TypesOfMealOfferingsAndRabbiShimonsHalves
