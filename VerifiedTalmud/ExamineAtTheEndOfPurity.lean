import VerifiedTalmud.Catalog
/-! 11a:14–15. The first flag marks the view that there are two sources of blood, the second a woman at the end of the days of the blood of purity. For Rav it is one source, which the Torah declared impure and then pure, so no examination is needed. The flags are as above. Levi holds there are two sources, so she should examine herself lest the impure source has not stopped; Levi is the Amora Levi ben Sisi. -/
namespace Talmud.ExamineAtTheEndOfPurity
open Catalog

def paragraph14 : List String := ["הניחא", "לרב", "דאמר", "מעין", "אחד", "הוא", "התורה", "טמאתו", "והתורה", "טהרתו", "שפיר"]
def paragraph15 : List String := ["אלא", "ללוי", "דאמר", "שני", "מעינות", "הם", "תבדוק", "דילמא", "אכתי", "לא", "פסק", "ההוא", "מעין", "טמא", "אמר", "לך", "לוי", "הא", "מני"]

def words : List String := paragraph14 ++ paragraph15
abbrev mustExamineAtEnd (twoSources bloodOfPurity : Bool) : Bool := twoSources && bloodOfPurity

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["לרב", "דאמר"]) else
  if p = «levi-b-sisi» then decide ((words.drop 12).take 2 = ["ללוי", "דאמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 0).take 6 = ["הניחא", "לרב", "דאמר", "מעין", "אחד", "הוא"]) ∧
    (mustExamineAtEnd false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 11).take 7 = ["אלא", "ללוי", "דאמר", "שני", "מעינות", "הם", "תבדוק"]) ∧
    (mustExamineAtEnd true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ExamineAtTheEndOfPurity
