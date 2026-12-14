import VerifiedTalmud.Catalog
/-! 19a:14–15. The first flag records giving the water before offering the meal offering; the second takes Rabbi Shimon’s view, who offers first. After the fact it is valid. -/
namespace Talmud.OrderOfDrinkingAndTheMealOffering
open Catalog

def paragraph14 : List String := ["ובהשקאה", "גופה", "פליגי", "רבי", "שמעון", "ורבנן", "דרבנן", "סברי", "משקה", "ואח\"כ", "מקריב", "את", "מנחתה", "ורבי", "שמעון", "סבר", "מקריב", "את", "מנחתה", "ואחר", "כך", "משקה", "שנאמר", "(במדבר", "ה,", "כו)", "ואחר", "ישקה"]
def paragraph15 : List String := ["ואם", "השקה", "ואחר", "כך", "הקריב", "את", "מנחתה", "כשרה"]

def words : List String := paragraph14 ++ paragraph15
abbrev ideal (drinkFirst shimonView : Bool) := drinkFirst != shimonView
abbrev validAfter (drinkFirst offered : Bool) := offered || drinkFirst

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 3 = ["ורבי", "שמעון", "סבר"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 5 = ["משקה", "ואח\"כ", "מקריב", "את", "מנחתה"]) ∧
    (ideal true false = true ∧ ideal true true = false ∧ ideal false true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (d s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 8 = ["ואם", "השקה", "ואחר", "כך", "הקריב", "את", "מנחתה", "כשרה"]) ∧
    (validAfter d true = true ∧ (ideal d s = false → validAfter d true = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.OrderOfDrinkingAndTheMealOffering
