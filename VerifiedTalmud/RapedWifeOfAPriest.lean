import VerifiedTalmud.Catalog
/-! 56b:6–7. The first flag marks a priest’s wife; the second marks consent. Rava has the husband flogged for a priest’s wife. For an Israelite’s wife only willing relations forbid her; the priest’s wife is the case forbidden even when taken by force. -/
namespace Talmud.RapedWifeOfAPriest
open Catalog

def paragraph6 : List String := ["אמר", "רבא", "אשת", "כהן", "שנאנסה", "בעלה", "לוקה", "עליה", "משום", "זונה", "משום", "זונה", "אין", "משום", "טומאה", "לא", "אימא", "אף", "משום", "זונה"]
def paragraph7 : List String := ["מתיב", "רבי", "זירא", "(במדבר", "ה,", "יג)", "והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת", "ויש", "לך", "אחרת", "שאע\"פ", "שנתפשה", "אסורה", "ואי", "זו", "זו", "אשת", "כהן"]

def words : List String := paragraph6 ++ paragraph7
abbrev forbiddenToHusband (priestWife consented : Bool) : Bool := consented || priestWife

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-zera» then decide ((words.drop 22).take 1 = ["זירא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 2).take 6 = ["אשת", "כהן", "שנאנסה", "בעלה", "לוקה", "עליה"]) ∧
    (forbiddenToHusband p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 26).take 7 = ["והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת"]) ∧
    (forbiddenToHusband false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RapedWifeOfAPriest
