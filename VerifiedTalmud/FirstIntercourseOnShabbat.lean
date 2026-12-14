import VerifiedTalmud.Catalog
/-! 5b:8–10. The flags select Rabbi Yehuda’s view that unintended acts are forbidden and mark an intended wound. Only on Rabbi Yehuda’s view; on Rabbi Shimon’s an unintended act is permitted. -/
namespace Talmud.FirstIntercourseOnShabbat
open Catalog

def paragraph8 : List String := ["ואם", "תימצי", "לומר", "להנאת", "עצמו", "הוא", "צריך", "ודם", "ממילא", "קאתי", "הלכה", "כרבי", "יהודה", "או", "הלכה", "כר\"ש"]
def paragraph9 : List String := ["ואם", "תימצי", "לומר", "הלכה", "כר'", "יהודה", "מקלקל", "בחבורה", "או", "מתקן", "בחבורה", "הוא"]
def paragraph10 : List String := ["ואם", "תימצי", "לומר", "מקלקל", "בחבורה", "הוא", "במקלקל", "הלכה", "כרבי", "יהודה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev forbiddenAct (yehudaView intended : Bool) : Bool := intended || yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 1 = ["יהודה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 6 = ["מקלקל", "בחבורה", "או", "מתקן", "בחבורה", "הוא"]) ∧
    (forbiddenAct true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 4 = ["במקלקל", "הלכה", "כרבי", "יהודה"]) ∧
    (forbiddenAct y false = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.FirstIntercourseOnShabbat
