import VerifiedTalmud.Catalog
/-! 26a:5–6. The first flag marks a sexually underdeveloped woman, the second Rabbi Shimon ben Elazar’s view. The baraita lists her among those who drink or forfeit, against Rav Naḥman. Rabbi Shimon ben Elazar: an aylonit neither drinks nor collects her marriage contract, since the verse speaks of one who can bear seed. -/
namespace Talmud.BarrenWomanAndTheSotaWaters
open Catalog

def paragraph5 : List String := ["אשת", "ממזר", "לממזר", "ואשת", "נתין", "לנתין", "ואשת", "גר", "ועבד", "משוחרר", "ואיילונית", "או", "שותה", "או", "לא", "נוטלת", "כתובה", "קתני", "מיהא", "איילונית", "תיובתיה", "דרב", "נחמן"]
def paragraph6 : List String := ["אמר", "לך", "רב", "נחמן", "תנאי", "היא", "ואנא", "דאמרי", "כי", "האי", "תנא", "דתניא", "ר'", "שמעון", "בן", "אלעזר", "אומר", "איילונית", "לא", "שותה", "ולא", "נוטלת", "כתובה", "שנאמר", "(במדבר", "ה,", "כח)", "ונקתה", "ונזרעה", "זרע", "מי", "שדרכה", "להזריע", "יצאתה", "זו", "שאין", "דרכה", "להזריע"]

def words : List String := paragraph5 ++ paragraph6
abbrev drinks (aylonit shimonBenElazarView : Bool) : Bool := !(aylonit && shimonBenElazarView)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 21).take 2 = ["דרב", "נחמן"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 35).take 4 = ["ר'", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 17).take 6 = ["קתני", "מיהא", "איילונית", "תיובתיה", "דרב", "נחמן"]) ∧
    (drinks true false = true ∧ drinks false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 40).take 6 = ["איילונית", "לא", "שותה", "ולא", "נוטלת", "כתובה"]) ∧
    (drinks a true = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BarrenWomanAndTheSotaWaters
