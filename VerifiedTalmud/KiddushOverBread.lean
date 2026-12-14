import VerifiedTalmud.Catalog
/-! 106b:1. The flag marks an occasion on which bread was dearer to him. The report gives his preference as the only factor. Kiddush over bread follows the washing. The model allows recitation after washing exactly in that form. -/
namespace Talmud.KiddushOverBread
open Catalog

def words : List String := ["הנוטל", "ידיו", "לא", "יקדש", "אמר", "להו", "רב", "יצחק", "בר", "שמואל", "בר", "מרתא", "אכתי", "לא", "נח", "נפשיה", "דרב", "שכחנינהו", "לשמעתתיה", "זמנין", "סגיאין", "הוה", "קאימנא", "קמיה", "דרב", "זימנין", "דחביבא", "עליה", "ריפתא", "מקדש", "אריפתא", "זימנין", "דחביבא", "ליה", "חמרא", "מקדש", "אחמרא"]

abbrev overBread (prefersBread : Bool) := prefersBread
abbrev mayRecite (washed onBread : Bool) := !washed || onBread

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((words.drop 7).take 5 = ["יצחק", "בר", "שמואל", "בר", "מרתא"]) else
  if p = «rav» then decide ((words.drop 16).take 1 = ["דרב"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 6 = ["זימנין", "דחביבא", "עליה", "ריפתא", "מקדש", "אריפתא"] ∧
     (words.drop 31).take 6 = ["זימנין", "דחביבא", "ליה", "חמרא", "מקדש", "אחמרא"]) ∧
    (overBread a ≠ overBread b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["הנוטל", "ידיו", "לא", "יקדש"]) ∧
    (mayRecite true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.KiddushOverBread
