import VerifiedTalmud.Catalog
/-! 48b:11. The first opinion permits ordinary vegetables in the rainy season. Rabbi Yose objects because falling leaves fertilize them. Only this combination separates their rulings. Neither view permits lettuce in either season or any of these vegetables in the hot season. -/
namespace Talmud.VegetablesUnderTheAshera
open Catalog

def words : List String := ["מתני׳", "זורעין", "תחתיה", "ירקות", "בימות", "הגשמים", "אבל", "לא", "בימות", "החמה", "והחזירין", "לא", "בימות", "החמ'", "ולא", "בימות", "הגשמים", "ר'", "יוסי", "אומר", "אף", "לא", "ירקות", "בימות", "הגשמים", "מפני", "שהנביה", "נושרת", "עליהן", "והוה", "להן", "לזבל:"]

def plant (yose rainy lettuce : Bool) := rainy && !lettuce && !yose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 1 = ["יוסי"]) else
  false

theorem textualCase (r l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 5 = ["זורעין", "תחתיה", "ירקות", "בימות", "הגשמים"] ∧
     (words.drop 18).take 7 = ["יוסי", "אומר", "אף", "לא", "ירקות", "בימות", "הגשמים"]) ∧
    (plant false r l ≠ plant true r l ↔ r = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> decide

theorem consequence (y r l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 7 = ["והחזירין", "לא", "בימות", "החמ'", "ולא", "בימות", "הגשמים"] ∧
     (words.drop 25).take 7 = ["מפני", "שהנביה", "נושרת", "עליהן", "והוה", "להן", "לזבל:"]) ∧
    (plant y r true = false ∧ plant y false l = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases r <;> cases l <;> decide

end Talmud.VegetablesUnderTheAshera
