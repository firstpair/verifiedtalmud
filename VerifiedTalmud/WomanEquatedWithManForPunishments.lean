import VerifiedTalmud.Catalog
/-! 35a:8–10. Rav Yehuda in Rav’s name, and the school of Rabbi Yishmael, read: a man or a woman. Flags: a woman, a time-bound mitzva, a positive mitzva. Only time-bound positive mitzvot exempt women. Atonement shows only divine pity for a woman; one could not infer civil judgments, which concern men engaged in commerce. The flags mark an inference from atonement and a commercial matter. -/
namespace Talmud.WomanEquatedWithManForPunishments
open Catalog

def paragraph8 : List String := ["וכל", "מצות", "לא", "תעשה", "וכו'", "מנהני", "מילי", "אמר", "רב", "יהודה", "אמר", "רב", "וכן", "תנא", "דבי", "ר'", "ישמעאל", "אמר", "קרא", "(במדבר", "ה,", "ו)", "איש", "או", "אשה", "כי", "יעשו", "מכל", "חטאת", "האדם", "השוה", "הכתוב", "אשה", "לאיש", "לכל", "עונשים", "שבתורה"]
def paragraph9 : List String := ["דבי", "רבי", "אליעזר", "תנא", "אמר", "קרא", "(שמות", "כא,", "א)", "אשר", "תשים", "לפניהם", "השוה", "הכתוב", "אשה", "לאיש", "לכל", "דינים", "שבתורה", "דבי", "חזקיה", "תנא", "אמר", "קרא", "(שמות", "כא,", "כט)", "והמית", "איש", "או", "אשה", "השוה", "הכתוב", "אשה", "לאיש", "לכל", "מיתות", "שבתורה"]
def paragraph10 : List String := ["וצריכא", "דאי", "אשמעינן", "הך", "קמייתא", "משום", "כפרה", "חס", "רחמנא", "עלה", "אבל", "דינין", "אימא", "איש", "דבר", "משא", "ומתן", "אין", "אשה", "לא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev bound (isWoman timeBound positive : Bool) := !isWoman || !(timeBound && positive)
abbrev inferable (fromAtonement concernsCommerce : Bool) := fromAtonement && !concernsCommerce

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 10).take 3 = ["אמר", "רב", "וכן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 16).take 1 = ["ישמעאל"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 57).take 1 = ["חזקיה"]) else
  false

theorem textualCase (w t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 30).take 7 = ["השוה", "הכתוב", "אשה", "לאיש", "לכל", "עונשים", "שבתורה"]) ∧
    (bound w t false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 85).take 10 = ["אבל", "דינין", "אימא", "איש", "דבר", "משא", "ומתן", "אין", "אשה", "לא"]) ∧
    (inferable a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WomanEquatedWithManForPunishments
