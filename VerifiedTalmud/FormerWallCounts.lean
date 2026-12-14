import VerifiedTalmud.Catalog
/-! 3b:15. The flags record a wall now and a wall in the past, following the teaching quoted in the name of Rabbi Eliezer bar Yose. Only a place that never had a wall is excluded in this model. -/
namespace Talmud.FormerWallCounts
open Catalog

def words : List String := ["ואמר", "ריב\"ל", "כרך", "שחרב", "ולבסוף", "ישב", "נדון", "ככרך", "מאי", "חרב", "אילימא", "חרבו", "חומותיו", "ישב", "אין", "לא", "ישב", "לא", "והא", "תניא", "רבי", "אליעזר", "בר", "יוסי", "אומר", "(ויקרא", "כה,", "ל)", "אשר", "לוא", "חומה", "אף", "על", "פי", "שאין", "לו", "עכשיו", "והיה", "לו", "קודם", "לכן"]

abbrev walled (now before : Bool) := now || before

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 21).take 3 = ["אליעזר", "בר", "יוסי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 31).take 10 = ["אף", "על", "פי", "שאין", "לו", "עכשיו", "והיה", "לו", "קודם", "לכן"]) ∧
    (walled false b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n b : Bool) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 28).take 3 = ["אשר", "לוא", "חומה"]) ∧
    (walled n b = false ↔ n = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

end Talmud.FormerWallCounts
