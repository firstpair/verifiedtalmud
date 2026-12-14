import VerifiedTalmud.Catalog
/-! 104b:9–10. The flag marks a meal offering, the number counts donors. Everything comes in partnership except the meal offering, written of a single soul. The flags mark a poor man and a meal offering. A poor man brings a meal offering, and God counts it as though he offered his soul. -/
namespace Talmud.MealOfferingOfTheSoul
open Catalog

def paragraph9 : List String := ["תניא", "נמי", "הכי", "רבי", "אומר", "(ויקרא", "כב,", "יח)", "אשר", "יקריב", "קרבנו", "לכל", "נדריהם", "ולכל", "נדבותם", "אשר", "יקריבו", "לה'", "הכל", "באין", "בשותפות", "לא", "סילק", "הכתוב", "אלא", "מנחה", "שנאמר", "נפש"]
def paragraph10 : List String := ["אמר", "ר'", "יצחק", "מפני", "מה", "נשתנית", "מנחה", "שנאמר", "בה", "נפש", "אמר", "הקדוש", "ברוך", "הוא", "מי", "דרכו", "להביא", "מנחה", "עני", "מעלה", "אני", "עליו", "כאילו", "הקריב", "נפשו", "לפני"]

def words : List String := paragraph9 ++ paragraph10
abbrev jointOk (mealOffering : Bool) (donors : Nat) : Bool := !mealOffering || decide (donors ≤ 1)
abbrev asIfSoul (poor mealOffering : Bool) : Bool := poor && mealOffering

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 1 = ["רבי"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 29).take 2 = ["ר'", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 21).take 7 = ["לא", "סילק", "הכתוב", "אלא", "מנחה", "שנאמר", "נפש"]) ∧
    (jointOk true 2 = false ∧ jointOk false 2 = true ∧ jointOk true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 47).take 7 = ["מעלה", "אני", "עליו", "כאילו", "הקריב", "נפשו", "לפני"]) ∧
    (asIfSoul true true = true ∧ asIfSoul p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MealOfferingOfTheSoul
