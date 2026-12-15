import VerifiedTalmud.Catalog
/-! 29a:4–5. A person is not particular the first year, nor the second, but is particular in the third: three years, one each. The flags mark that the owners are particular, like the house of bar Elyashiv, and that one follows Rava’s reason. Then presumption would arise at once, making the measure depend on persons, which Abaye rejects. -/
namespace Talmud.BarElyashivWouldBeParticular
open Catalog

def paragraph4 : List String := ["אלא", "אמר", "רבא", "שתא", "קמייתא", "לא", "קפיד", "איניש", "תרתי", "לא", "קפיד", "תלת", "קפיד"]
def paragraph5 : List String := ["א\"ל", "אביי", "אלא", "מעתה", "כגון", "הני", "דבי", "בר", "אלישיב", "דקפדי", "אפילו", "אמאן", "דחליף", "אמיצרא", "דידהו", "הכי", "נמי", "דלאלתר", "הוי", "חזקה", "וכי", "תימא", "הכי", "נמי", "אם", "כן", "נתת", "דבריך", "לשיעורין"]

def words : List String := paragraph4 ++ paragraph5
abbrev yearsUntilParticular (first second third : Nat) : Nat := first + second + third
abbrev immediatePresumption (particular followsRava : Bool) : Bool := particular && followsRava

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 10 = ["שתא", "קמייתא", "לא", "קפיד", "איניש", "תרתי", "לא", "קפיד", "תלת", "קפיד"]) ∧
    (a = 1 → b = 1 → c = 1 → yearsUntilParticular a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold yearsUntilParticular
  omega

theorem consequence (p r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 28).take 5 = ["הכי", "נמי", "דלאלתר", "הוי", "חזקה"]) ∧
    (immediatePresumption p r = true ↔ p = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.BarElyashivWouldBeParticular
