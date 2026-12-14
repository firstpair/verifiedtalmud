import VerifiedTalmud.Catalog
/-! 28a:11–13. The flags mark a positive mitzva and one bound to a time. Sukka is both, so the general rule already exempts women; Rabbah calls one source a received halakha supported by a verse. The flags mark that men are liable and that the verse equates women with men for all punishments in the Torah, as Rav Yehuda says in Rav’s name and the school of Rabbi Yishmael taught. -/
namespace Talmud.HomebornWomenAndYomKippur
open Catalog

def paragraph11 : List String := ["אמר", "מר", "האזרח", "להוציא", "את", "הנשים", "למימרא", "דאזרח", "בין", "נשים", "בין", "גברי", "משמע", "והתניא", "האזרח", "לרבות", "את", "הנשים", "האזרחיות", "שחייבות", "בעינוי", "אלמא", "אזרח", "גברי", "משמע", "אמר", "רבה", "הלכתא", "נינהו", "ואסמכינהו", "רבנן", "אקראי"]
def paragraph12 : List String := ["הי", "קרא", "והי", "הלכתא", "ותו", "קרא", "למה", "לי", "הלכתא", "למה", "לי", "הא", "סוכה", "מצות", "עשה", "שהזמן", "גרמא", "וכל", "מצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות"]
def paragraph13 : List String := ["יום", "הכפורים", "מדרב", "יהודה", "אמר", "רב", "נפקא", "דאמר", "רב", "יהודה", "אמר", "רב", "וכן", "תנא", "דבי", "רבי", "ישמעאל", "אמר", "קרא", "(במדבר", "ה,", "ו)", "איש", "או", "אשה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev womenExempt (positive timeBound : Bool) := positive && timeBound
abbrev womenLiable (menLiable equated : Bool) := menLiable && equated

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 25).take 2 = ["אמר", "רבה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 63).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 59).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 70).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 49).take 7 = ["וכל", "מצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות"]) ∧
    (womenExempt p t = true ↔ p = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 56).take 7 = ["יום", "הכפורים", "מדרב", "יהודה", "אמר", "רב", "נפקא"]) ∧
    (womenLiable true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HomebornWomenAndYomKippur
