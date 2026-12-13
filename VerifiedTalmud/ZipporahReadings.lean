import VerifiedTalmud.Catalog
/-! Identify Zipporah across four passages. Preserve the three competing readings of the pronoun in Jerusalem Nedarim. No speaker is assigned a view that the passage leaves anonymous. -/
namespace Talmud.ZipporahReadings
open Catalog

def az : List String := ["ותקח", "צפורה", "צר", "קרי", "ביה", "ותקח", "והכתיב", "ותכרות", "קרי", "ביה", "ותכרת", "דאמרה", "לאיניש", "אחרינא", "ועבד", "ואיבעית", "אימא", "אתיא", "איהי", "ואתחלה", "ואתא", "משה", "ואגמרה:"]
def nd : List String := ["בשעה", "שנתרשל", "משה", "רבינו", "מן", "המילה", "באו", "אף", "וחימה", "ובלעוהו", "ולא", "שיירו", "ממנו", "אלא", "רגליו", "מיד", "ותקח", "צפורה", "צור", "ותכרת", "את", "ערלת", "בנה", "(שמות", "ד,", "כה)", "מיד", "וירף", "ממנו"]
def mk : List String := ["כיוצא", "בדבר", "אתה", "אומר", "(במדבר", "יב,", "א)", "על", "אודות", "האשה", "הכושית", "אשר", "לקח", "וכי", "כושית", "שמה", "והלא", "ציפורה", "שמה", "אלא", "מה", "כושית", "משונה", "בעורה", "אף", "ציפורה", "משונה", "במעשיה", "כיוצא", "בדבר", "אתה", "אומר", "(ירמיהו", "לח,", "ז)", "וישמע", "עבד", "מלך", "הכושי", "וכי", "כושי", "שמו", "והלא", "צדקיה", "שמו", "אלא", "מה", "כושי", "משונה", "בעורו", "אף", "צדקיה", "משונה", "במעשיו"]
def jt : List String := ["וַתִּקַּח", "צִפּוֹרָה", "צֹר", "וַתִּכְרוֹת", "אֶת", "עָרְלַת", "בְּנָהּ", "וַתַּגַּע", "לְרַגְלָיו", "וגו׳.", "רִבִּי", "יוּדָה", "וְרִבִּי", "נֶחֶמְיָה", "וְרַבָּנִין.", "חַד", "אָמַר.", "לְרַגְלָיו", "שֶׁלְּמֹשֶׁה.", "וְחָרָנָה", "אָמַר.", "לְרַגְלָיו", "שֶׁלְּמַלְאָךְ.", "וְחָרָנָה", "אָמַר.", "לְרַגְלָיו", "שֶׁלְּתִינּוֹק."]

def identifies (p : Person) (form : Option String) :=
  if p = «zipporah» then ["צפורה","ציפורה","צִפּוֹרָה"].any (fun s => some s == form)
  else if p = «moses» then ["משה","שֶׁלְּמֹשֶׁה."].any (fun s => some s == form)
  else if p = «zedekiah» then form == some "צדקיה"
  else false

theorem division :
    identifies «zipporah» az[1]? = true ∧ identifies «moses» az[21]? = true ∧
    (az.drop 11).take 4 = ["דאמרה","לאיניש","אחרינא","ועבד"] ∧
    az.drop 17 = ["אתיא","איהי","ואתחלה","ואתא","משה","ואגמרה:"] := by decide

theorem intervention :
    identifies «moses» nd[2]? = true ∧ identifies «zipporah» nd[17]? = true ∧
    nd[15]? = some "מיד" ∧ nd[26]? = nd[15]? ∧
    (nd.drop 27).take 2 = ["וירף","ממנו"] := by decide

theorem contrast :
    identifies «zipporah» mk[17]? = true ∧ mk[25]? = mk[17]? ∧
    identifies «zedekiah» mk[43]? = true ∧ mk[51]? = mk[43]? ∧
    (mk.drop 26).take 2 = ["משונה","במעשיה"] ∧ mk.drop 52 = ["משונה","במעשיו"] := by decide

def alternatives := [jt[18]?, jt[22]?, jt[26]?]
theorem pronoun :
    identifies «zipporah» jt[1]? = true ∧
    [jt[17]?,jt[21]?,jt[25]?] = List.replicate 3 jt[8]? ∧
    alternatives.Nodup ∧
    alternatives.filter (identifies «moses») = [some "שֶׁלְּמֹשֶׁה."] := by decide

end Talmud.ZipporahReadings
