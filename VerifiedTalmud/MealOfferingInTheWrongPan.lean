import VerifiedTalmud.Catalog
/-! 102b:19. The flags mark Rabbi Shimon’s view and that the offering matches the vow. What he brought is valid as brought, but on the first view he has not fulfilled his vow. Rabbi Shimon: he has also fulfilled his vow. Plain Rabbi Shimon of a baraita is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.MealOfferingInTheWrongPan
open Catalog

def words : List String := ["תנו", "רבנן", "מה", "שהביא", "הביא", "וידי", "נדרו", "לא", "יצא", "ר'", "שמעון", "אומר", "אף", "ידי", "נדרו", "נמי", "יצא:"]

abbrev vowFulfilled (simeonView matchesVow : Bool) : Bool := matchesVow || simeonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 2 = ["ר'", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 7 = ["מה", "שהביא", "הביא", "וידי", "נדרו", "לא", "יצא"]) ∧
    (vowFulfilled false false = false ∧ vowFulfilled s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 4 = ["אף", "ידי", "נדרו", "נמי"]) ∧
    (vowFulfilled true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MealOfferingInTheWrongPan
