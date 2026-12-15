import VerifiedTalmud.Catalog
/-! 59a:1–2. The first flag is Rabbi Yoḥanan’s view in this version, the second that the man removed the hair of the armpit or pubic hair. He is flogged under “a man shall not put on a woman’s garment”; for the baraita it is only a rabbinic prohibition. The first flag says he wears the other sex’s garment, the second that he sits among them. Wearing the garment alone is no abomination; the verse forbids wearing it to mingle with the other sex. -/
namespace Talmud.RemovingHairLikeAWomansGarment
open Catalog

def paragraph1 : List String := ["איכא", "דאמרי", "אמר", "ר'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "המעביר", "בית", "השחי", "ובית", "הערוה", "לוקה", "משום", "(דברים", "כב,", "ה)", "לא", "ילבש", "גבר", "שמלת", "אשה", "מיתיבי", "העברת", "שיער", "אינה", "מדברי", "תורה", "אלא", "מדברי", "סופרים", "הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "המעביר", "בית", "השחי", "ובית", "הערוה", "הרי", "זה", "עובר", "משום", "לא", "ילבש", "גבר", "שמלת", "אשה"]
def paragraph2 : List String := ["ותנא", "קמא", "האי", "לא", "ילבש", "גבר", "מאי", "דריש", "ביה", "מיבעי", "ליה", "לכדתניא", "(דברים", "כב,", "ה)", "לא", "יהיה", "כלי", "גבר", "על", "אשה", "מאי", "תלמוד", "לומר", "אם", "שלא", "ילבש", "איש", "שמלת", "אשה", "ואשה", "שמלת", "איש", "הרי", "כבר", "נאמר", "תועבה", "היא", "ואין", "כאן", "תועבה"]

def words : List String := paragraph1 ++ paragraph2
abbrev flogged (yochananView removes : Bool) : Bool := yochananView && removes
abbrev abomination (crossDressed sitsAmongOthers : Bool) : Bool := crossDressed && sitsAmongOthers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 4).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 3 = ["ובית", "הערוה", "לוקה"]) ∧
    (flogged true r = r ∧ flogged false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 87).take 8 = ["הרי", "כבר", "נאמר", "תועבה", "היא", "ואין", "כאן", "תועבה"]) ∧
    (abomination true s = s ∧ abomination false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RemovingHairLikeAWomansGarment
