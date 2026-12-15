import VerifiedTalmud.Catalog
/-! 56a:15. Consider only the northern location requirement, with animal and receiver positions held fixed. Treat absence of a requirement on the slaughterer as freedom of position for this test. -/
namespace Talmud.WhoMustStandInTheNorth
open Catalog

def words : List String := ["אלא", "לעולם", "כדקאמרינן", "מעיקרא", "אותו", "בצפון", "ואין", "השוחט", "בצפון", "ודקא", "קשיא", "לך", "מדר'", "אחייה", "נפקא", "דר'", "אחייה", "לאו", "למעוטי", "שוחט", "בצפון", "הוא", "דאתא", "אלא", "הכי", "קאמר", "אין", "השוחט", "בצפון", "אבל", "מקבל", "בצפון"]

abbrev sufficient (animal _slaughterer receiver : Bool) := animal && receiver

def inPassage (p : Person) : Bool :=
  if p = «rebbi-ahiyya» then decide ((words.drop 15).take 2 = ["דר'", "אחייה"]) else
  false

theorem textualCase (a r : Bool) :
    (inPassage «rebbi-ahiyya» = true ∧
     (words.drop 4).take 5 = ["אותו", "בצפון", "ואין", "השוחט", "בצפון"]) ∧
    (sufficient a true r = sufficient a false r) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rebbi-ahiyya» = true ∧
     (words.drop 26).take 6 = ["אין", "השוחט", "בצפון", "אבל", "מקבל", "בצפון"]) ∧
    (sufficient true s r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.WhoMustStandInTheNorth
