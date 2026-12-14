import VerifiedTalmud.Catalog
/-! 14a:3–5. Shmuel: everything follows the full ripening of the fruit, except grain and olives, which follow a third of their growth (years 1 and 2 stand for the two dates). His third statement is the ruling like Rabbi Shimon Shezuri. The first flag marks wine or oil, the second a liquid. Nothing mixes except wine and oil. -/
namespace Talmud.WineAndOilDoMix
open Catalog

def paragraph3 : List String := ["ואי", "אשמעינן", "הני", "תרתי", "ה\"א", "קשיא", "דשמואל", "אדשמואל", "קמ\"ל", "הכל", "הולך", "אחר", "גמר", "פרי"]
def paragraph4 : List String := ["ואי", "אשמעינן", "הכל", "הולך", "אחר", "גמר", "פרי", "הוה", "אמינא", "אפילו", "תבואה", "וזיתים", "נמי", "קמ\"ל", "הלכה", "כר'", "שמעון", "שזורי", "במאי", "דפליג"]
def paragraph5 : List String := ["ולשמעינן", "הני", "תרתי", "לכל", "אין", "בילה", "למה", "לי", "הא", "קמ\"ל", "דליין", "ושמן", "יש", "בילה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev tithingYear (grainOrOlive : Bool) (thirdGrown ripened : Nat) : Nat := if grainOrOlive then thirdGrown else ripened
abbrev mixes (wineOrOil liquid : Bool) : Bool := wineOrOil && liquid

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 2 = ["דשמואל", "אדשמואל"]) else
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 29).take 3 = ["כר'", "שמעון", "שזורי"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 9).take 5 = ["הכל", "הולך", "אחר", "גמר", "פרי"]) ∧
    (tithingYear false 1 2 = 2 ∧ tithingYear true 1 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 42).take 6 = ["הא", "קמ\"ל", "דליין", "ושמן", "יש", "בילה"]) ∧
    (mixes w l = true ↔ (w = true ∧ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

end Talmud.WineAndOilDoMix
