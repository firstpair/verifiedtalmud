import VerifiedTalmud.Catalog
/-! 95b:10–12. A hand and a finger. Rabbi Eliezer son of Rabbi Yose the Galilean speaks of Gabriel’s scythe, and Rabbi Shimon ben Yoḥai of the season of ripening fruit, with Rav Pappa’s proverb. Clapped hands, and ears opened to hear the song of the heavenly creatures. An anonymous view speaks of a breath in their nostrils. -/
namespace Talmud.HowTheCampWasStruck
open Catalog

def paragraph10 : List String := ["במה", "הכם", "רבי", "אליעזר", "אומר", "ביד", "הכם", "שנאמר", "(שמות", "יד,", "לא)", "וירא", "ישראל", "את", "היד", "הגדולה", "היד", "שעתידה", "ליפרע", "מסנחריב", "רבי", "יהושע", "אומר", "באצבע", "הכם", "שנאמר", "(שמות", "ח,", "טו)", "ויאמרו", "החרטמים", "אל", "פרעה", "אצבע", "אלהים", "היא", "היא", "אצבע", "שעתידה", "ליפרע", "מסנחריב", "ר'", "אליעזר", "בנו", "של", "ר'", "יוסי", "הגלילי", "אומר", "אמר", "לו", "הקב\"ה", "לגבריאל", "מגלך", "נטושה", "אמר", "לפניו", "רבונו", "של", "עולם", "נטושה", "ועומדת", "מששת", "ימי", "בראשית", "שנאמר", "(ישעיהו", "כא,", "טו)", "מפני", "חרבות", "נדדו", "וגו'"]
def paragraph11 : List String := ["ר'", "שמעון", "בן", "יוחי", "אומר", "אותו", "הפרק", "זמן", "בישול", "פירות", "היה", "אמר", "לו", "הקב\"ה", "לגבריאל", "כשאתה", "יוצא", "לבשל", "פירות", "הזקק", "להם", "שנאמר", "(ישעיהו", "כח,", "יט)", "מידי", "עברו", "יקח", "אתכם", "כי", "בבקר", "בבקר", "יעבור", "ביום", "ובלילה", "והיה", "רק", "זועה", "הבין", "שמועה", "וגו'", "אמר", "רב", "פפא", "היינו", "דאמרי", "אינשי", "אגב", "אורחך", "לבעל", "דבבך", "אישתמע"]
def paragraph12 : List String := ["ויש", "אומרים", "בחוטמן", "נשף", "בהן", "ומתו", "שנאמר", "(ישעיהו", "מ,", "כד)", "וגם", "נשף", "בהם", "ויבשו", "ר'", "ירמיה", "בר", "אבא", "אמר", "כפיים", "ספק", "להם", "ומתו", "שנאמר", "(יחזקאל", "כא,", "כב)", "וגם", "אני", "(הכתי)", "[אכה]", "כפי", "אל", "כפי", "והניחותי", "חמתי", "ר'", "יצחק", "נפחא", "אמר", "אזנים", "גלה", "להם", "ושמעו", "שירה", "מפי", "חיות", "ומתו", "שנאמר", "(ישעיהו", "לג,", "ג)", "מרוממתך", "נפצו", "גוים"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev meansOf (p : Person) : Option String := if p = «rabbi-eliezer-b-hyrcanus» then some "יד" else if p = «rabbi-yehoshua-b-hananyah» then some "אצבע" else if p = «rav-yirmeyah-b-abba» then some "כפיים" else if p = «rabbi-yitzhak-nappaha» then some "אזנים" else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 4 = ["רבי", "אליעזר", "אומר", "ביד"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 20).take 4 = ["רבי", "יהושע", "אומר", "באצבע"]) else
  if p = «rabbi-eliezer-b-r-yose-hagelili» then decide ((words.drop 42).take 3 = ["אליעזר", "בנו", "של"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 74).take 4 = ["שמעון", "בן", "יוחי", "אומר"]) else
  if p = «rav-pappa» then decide ((words.drop 114).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 140).take 4 = ["ירמיה", "בר", "אבא", "אמר"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 162).take 3 = ["יצחק", "נפחא", "אמר"]) else
  if p = «sennacherib» then decide ((words.drop 19).take 1 = ["מסנחריב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «sennacherib» = true ∧
     (words.drop 2).take 5 = ["רבי", "אליעזר", "אומר", "ביד", "הכם"] ∧
     (words.drop 20).take 5 = ["רבי", "יהושע", "אומר", "באצבע", "הכם"]) ∧
    (meansOf «rabbi-eliezer-b-hyrcanus» = some "יד" ∧ meansOf «rabbi-yehoshua-b-hananyah» = some "אצבע") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «sennacherib» = true ∧
     (words.drop 144).take 4 = ["כפיים", "ספק", "להם", "ומתו"] ∧
     (words.drop 165).take 8 = ["אזנים", "גלה", "להם", "ושמעו", "שירה", "מפי", "חיות", "ומתו"]) ∧
    (meansOf «rav-yirmeyah-b-abba» = some "כפיים" ∧ meansOf «rabbi-yitzhak-nappaha» = some "אזנים") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HowTheCampWasStruck
