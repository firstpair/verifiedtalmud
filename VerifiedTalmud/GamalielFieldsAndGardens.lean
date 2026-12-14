import VerifiedTalmud.Catalog
/-! 68a:9–10. Assume the garden interpretation of the contested term. The added sale category consists of fields not already counted as gardens. In this comparison Rabban Shimon ben Gamliel adds fields without excluding gardens. -/
namespace Talmud.GamalielFieldsAndGardens
open Catalog

def paragraph9 : List String := ["מי", "סברת", "מאי", "שלחין", "באגי", "לא", "מאי", "שלחין", "גינונייתא", "שנאמר", "(שיר", "השירים", "ד,", "יג)", "שלחיך", "פרדס", "רמונים", "אבל", "באגי", "לא", "מיזדבני", "ואתא", "רבן", "שמעון", "בן", "גמליאל", "למימר", "אפילו", "באגי", "נמי", "מזדבני"]
def paragraph10 : List String := ["איכא", "דאמרי", "סברוה", "מאי", "שלחין", "גינוניאתא", "בשלמא", "למאן", "דאמר", "באגי", "אמר", "תנא", "קמא", "גנונייתא", "מיזדבן", "באגי", "לא", "מיזדבני", "ואתא", "רשב\"ג", "למימר", "אפילו", "באגי", "מיזדבני"]

def words : List String := paragraph9 ++ paragraph10
abbrev firstSale (garden _field : Bool) := garden
abbrev expandedSale (garden field : Bool) := garden || field

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 25).take 1 = ["גמליאל"]) else
  false

theorem textualCase (g f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 4 = ["לא", "מאי", "שלחין", "גינונייתא"] ∧
     (words.drop 17).take 4 = ["אבל", "באגי", "לא", "מיזדבני"]) ∧
    (expandedSale g f ≠ firstSale g f ↔ f = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases f <;> decide

theorem consequence (g f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 21).take 10 = ["ואתא", "רבן", "שמעון", "בן", "גמליאל", "למימר", "אפילו", "באגי", "נמי", "מזדבני"]) ∧
    (firstSale g f = true → expandedSale g f = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases f <;> decide

end Talmud.GamalielFieldsAndGardens
