import VerifiedTalmud.Catalog
/-! 100b:12. Seven sayings on Proverbs 15:15 and Ecclesiastes 10:9 follow in 100b:13–15. His reading concerns the compassionate. -/
namespace Talmud.MnemonicOfTheGoodHearted
open Catalog

def words : List String := ["[סימן", "זיר\"א", "רב\"א", "משרשי\"א", "חנינ\"א", "טובי\"ה", "ינא\"י", "יפ\"ה", "יוחנ\"ן", "מרח\"ם", "יהוש\"ע", "מקצ\"ר]"]

def context100bp13 : List String := ["אמר", "ר'", "זירא", "אמר", "רב", "מאי", "דכתיב", "(משלי", "טו,", "טו)", "כל", "ימי", "עני", "רעים", "אלו", "בעלי", "תלמוד", "וטוב", "לב", "משתה", "תמיד", "אלו", "בעלי", "משנה"]
def context100bp14 : List String := ["רבא", "אמר", "איפכא", "והיינו", "דאמר", "רב", "משרשיא", "משמיה", "דרבא", "מאי", "דכתיב", "(קהלת", "י,", "ט)", "מסיע", "אבנים", "יעצב", "בהם", "אלו", "בעלי", "משנה", "(קהלת", "י,", "ט)", "ובוקע", "עצים", "יסכן", "בם", "אלו", "בעלי", "תלמוד"]
def context100bp15 : List String := ["רבי", "חנינא", "אומר", "כל", "ימי", "עני", "רעים", "זה", "מי", "שיש", "לו", "אשה", "רעה", "וטוב", "לב", "משתה", "תמיד", "זה", "שיש", "לו", "אשה", "טובה", "רבי", "ינאי", "אומר", "כל", "ימי", "עני", "רעים", "זה", "אסטניס", "וטוב", "לב", "משתה", "תמיד", "זה", "שדעתו", "יפה", "רבי", "יוחנן", "אמר", "כל", "ימי", "עני", "רעים", "זה", "רחמני", "וטוב", "לב", "משתה", "תמיד", "זה", "אכזרי", "רבי", "יהושע", "בן", "לוי", "אמר", "כל", "ימי", "עני", "רעים", "זה"]
abbrev tags2381 : List (String × String) := [("Zeira",""),("Rava",""),("Mesharshiya",""),("Hanina","toviyya"),("Yannai","yafe"),("Yohanan","merahem"),("Yehoshua","mekatzer")]
def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context100bp13.drop 0).take 3 = ["אמר", "ר'", "זירא"]) else
  if p = «rav» then decide ((context100bp13.drop 3).take 3 = ["אמר", "רב", "מאי"]) else
  if p = «rava» then decide ((context100bp14.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rav-mesharshiya» then decide ((context100bp14.drop 5).take 2 = ["רב", "משרשיא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context100bp15.drop 0).take 3 = ["רבי", "חנינא", "אומר"]) else
  if p = «rabbi-yannai» then decide ((context100bp15.drop 22).take 3 = ["רבי", "ינאי", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context100bp15.drop 38).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((context100bp15.drop 53).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 4 = ["[סימן", "זיר\"א", "רב\"א", "משרשי\"א"]) ∧
    (tags2381.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 8).take 2 = ["יוחנ\"ן", "מרח\"ם"]) ∧
    (tags2381.lookup "Yohanan" = some "merahem") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MnemonicOfTheGoodHearted
