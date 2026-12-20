import VerifiedTalmud.Catalog
/-! 30b:3, 30b:10. Separate the breadth of suspicion from the status relevant to betrothal. The surrounding discussion includes Rabbi Meir on suspicion and Rabbi Yosei son of Rabbi Yehuda on initial acceptance. The case here presupposes completed acceptance. Link the commitment discussion including Rabban Shimon ben Gamliel, the scholar with Abba Shaul, blue dye, the tax story related by Rabbi Shimon ben Elazar, then return, a collector and inspecting one’s own firstborn. Number 31a from nineteen after the eighteen paragraphs on 30b. Check distinct increasing positions and the four-three split. -/
namespace Talmud.SuspicionAndTheSevenMemoryCues
open Catalog

def paragraph3 : List String := ["הגר", "שקיבל", "עליו", "דברי", "תורה", "אפי'", "נחשד", "לדבר", "אחד", "הוי", "חשוד", "לכל", "התורה", "כולה", "והרי", "הוא", "כישראל", "משומד", "נפקא", "מינה", "דאי", "קדיש", "קידושיו", "קידושין"]
def paragraph10 : List String := ["(סימן", "חב\"ר", "תלמי\"ד", "תכל\"ת", "מכ\"ם", "חז\"ר", "גבא\"י", "בעצמ\"ו)"]
def context30bp2 : List String := ["דתניא", "עם", "הארץ", "שקיבל", "עליו", "דברי", "חבירות", "ונחשד", "לדבר", "אחד", "נחשד", "לכל", "התורה", "כולה", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "אינו", "נחשד", "אלא", "לאותו", "דבר", "בלבד"]
def context30bp4 : List String := ["ת\"ר", "הבא", "לקבל", "דברי", "חבירות", "חוץ", "מדבר", "אחד", "אין", "מקבלין", "אותו", "עובד", "כוכבים", "שבא", "לקבל", "דברי", "תורה", "חוץ", "מדבר", "אחד", "אין", "מקבלין", "אותו", "ר'", "יוסי", "בר'", "יהודה", "אומר", "אפי'", "דקדוק", "אחד", "מדברי", "סופרים"]
def context30bp11 : List String := ["תנו", "רבנן", "הבא", "לקבל", "דברי", "חבירות", "צריך", "לקבל", "בפני", "שלשה", "חבירים", "ובניו", "ובני", "ביתו", "אינן", "צריכין", "לקבל", "בפני", "שלשה", "חבירים", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "בניו", "ובני", "ביתו", "צריכין", "לקבל", "בפני", "שלשה", "חבירים", "לפי", "שאינו", "דומה", "חבר", "שקיבל", "לבן", "חבר", "שקיבל:"]
def context30bp12 : List String := ["תנו", "רבנן", "הבא", "לקבל", "דברי", "חבירות", "צריך", "לקבל", "בפני", "ג'", "חבירים", "ואפילו", "תלמיד", "חכם", "צריך", "לקבל", "בפני", "שלשה", "חבירים", "זקן", "ויושב", "בישיבה", "אינו", "צריך", "לקבל", "בפני", "שלשה", "חבירים", "שכבר", "קיבל", "עליו", "משעה", "שישב", "אבא", "שאול", "אומר", "אף", "תלמיד", "חכם", "אינו", "צריך", "לקבל", "בפני", "שלשה", "חבירים", "ולא", "עוד", "אלא", "שאחרים", "מקבלין", "לפניו"]
def context30bp18 : List String := ["ר\"מ", "אומר", "אף", "הן", "צריכין", "לקבל", "עליהן", "דברי", "חבירות", "לכתחלה", "ר\"ש", "בן", "אלעזר", "אומר", "משום", "ר\"מ", "מעשה", "באשה", "אחת", "שנשאת", "לחבר", "והיתה", "קומעת", "לו", "תפילין", "על", "ידו", "נשאת", "לעם", "הארץ", "והיתה", "קושרת", "לו", "קשרי", "מוכס", "על", "ידו:"]
def context30bp16 : List String := ["תנו", "רבנן", "חבר", "שמת", "אשתו", "ובניו", "ובני", "ביתו", "הרי", "הן", "בחזקתן", "עד", "שיחשדו", "וכן", "חצר", "שמוכרין", "בה", "תכלת", "הרי", "היא", "בחזקתה", "עד", "שתיפסל:"]
def context31ap1 : List String := ["תנו", "רבנן", "וכולן", "שחזרו", "בהן", "אין", "מקבלין", "אותן", "עולמית", "דברי", "ר'", "מאיר", "רבי", "יהודה", "אומר", "חזרו", "במטמוניות", "אין", "מקבלין", "אותן", "בפרהסיא", "מקבלין", "אותן"]
def context31ap4 : List String := ["ת\"ר", "בראשונה", "היו", "אומרים", "חבר", "ונעשה", "גבאי", "דוחין", "אותו", "מחבירתו", "פירש", "אין", "מקבלין", "אותו", "חזרו", "לומר", "פירש", "הרי", "הוא", "ככל", "אדם"]
def context31ap7 : List String := ["תנו", "רבנן", "כל", "הבכורות", "אדם", "רואה", "חוץ", "משל", "עצמו", "ורואה", "את", "קדשיו", "ואת", "מעשרותיו", "ונשאל", "על", "טהרותיו"]
def words : List String := paragraph3 ++ paragraph10

def statusAfter (accepted suspect : Bool) := (accepted && suspect, accepted)
def positions : List Nat := [11,12,16,18,19,22,25]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context30bp2.drop 14).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((context30bp4.drop 24).take 3 = ["יוסי", "בר'", "יהודה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context30bp11.drop 20).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «abba-shaul» then decide ((context30bp12.drop 33).take 2 = ["אבא", "שאול"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((context30bp18.drop 10).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  false

theorem status (suspect : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 5).take 9 = ["אפי'", "נחשד", "לדבר", "אחד", "הוי", "חשוד", "לכל", "התורה", "כולה"] ∧
     (words.drop 20).take 4 = ["דאי", "קדיש", "קידושיו", "קידושין"]) ∧
    ((statusAfter true suspect).1 = suspect ∧ (statusAfter true suspect).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases suspect <;> decide

theorem sequence :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (context30bp11.drop 2).take 4 = ["הבא", "לקבל", "דברי", "חבירות"] ∧
     (context30bp12.drop 11).take 3 = ["ואפילו", "תלמיד", "חכם"] ∧
     (context30bp16.drop 14).take 4 = ["חצר", "שמוכרין", "בה", "תכלת"] ∧
     (context30bp18.drop 33).take 4 = ["קשרי", "מוכס", "על", "ידו:"] ∧
     (context31ap1.drop 2).take 3 = ["וכולן", "שחזרו", "בהן"] ∧
     (context31ap4.drop 4).take 3 = ["חבר", "ונעשה", "גבאי"] ∧
     (context31ap7.drop 2).take 7 = ["כל", "הבכורות", "אדם", "רואה", "חוץ", "משל", "עצמו"] ∧
     (words.drop 25).take 7 = ["חב\"ר", "תלמי\"ד", "תכל\"ת", "מכ\"ם", "חז\"ר", "גבא\"י", "בעצמ\"ו)"]) ∧
    (positions.Pairwise (· < ·) ∧ positions.length = 7 ∧ (positions.filter (· ≤ 18)).length = 4 ∧ (positions.filter (· > 18)).length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuspicionAndTheSevenMemoryCues
