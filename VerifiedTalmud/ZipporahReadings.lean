import VerifiedTalmud.CatalogAdditions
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

def interpreterWords : List String := ["דרש", "רבי", "יהודה", "בר", "ביזנא", "בשעה", "שנתרשל", "משה", "רבינו", "מן", "המילה", "באו", "אף", "וחימה", "ובלעוהו", "ולא", "שיירו", "ממנו", "אלא", "רגליו", "מיד", "ותקח", "צפורה", "צור", "ותכרת", "את", "ערלת", "בנה", "(שמות", "ד,", "כה)", "מיד", "וירף", "ממנו", "(שמות", "ד,", "כו)"]

def interpreter (p : Person) : Bool :=
  if p = «rabbi-yehuda-b-bizna» then decide ((interpreterWords.drop 1).take 4 = ["רבי", "יהודה", "בר", "ביזנא"]) else
  false

def citationWords : List String := ["כיוצא", "בדבר", "אתה", "אומר", "(במדבר", "יב,", "א)", "על", "אודות", "האשה", "הכושית", "אשר", "לקח", "וכי", "כושית", "שמה", "והלא", "ציפורה", "שמה", "אלא", "מה", "כושית", "משונה", "בעורה", "אף", "ציפורה", "משונה", "במעשיה", "כיוצא", "בדבר", "אתה", "אומר", "(ירמיהו", "לח,", "ז)", "וישמע", "עבד", "מלך", "הכושי", "וכי", "כושי", "שמו", "והלא", "צדקיה", "שמו", "אלא", "מה", "כושי", "משונה", "בעורו", "אף", "צדקיה", "משונה", "במעשיו"]

def citation (p : Person) : Bool :=
  if p = «jeremiah» then decide ((citationWords.drop 32).take 3 = ["(ירמיהו", "לח,", "ז)"]) else
  if p = «ebed-melech-the-kushite» then decide ((citationWords.drop 36).take 3 = ["עבד", "מלך", "הכושי"]) else
  false

theorem division :
    identifies «zipporah» az[1]? = true ∧ identifies «moses» az[21]? = true ∧
    (az.drop 11).take 4 = ["דאמרה","לאיניש","אחרינא","ועבד"] ∧
    az.drop 17 = ["אתיא","איהי","ואתחלה","ואתא","משה","ואגמרה:"] := by decide

theorem intervention :
    (interpreter «rabbi-yehuda-b-bizna» = true) ∧
    (identifies «moses» nd[2]? = true ∧ identifies «zipporah» nd[17]? = true ∧
    nd[15]? = some "מיד" ∧ nd[26]? = nd[15]? ∧
    (nd.drop 27).take 2 = ["וירף","ממנו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem contrast :
    (citation «jeremiah» = true ∧
     citation «ebed-melech-the-kushite» = true) ∧
    (identifies «zipporah» mk[17]? = true ∧ mk[25]? = mk[17]? ∧
    identifies «zedekiah» mk[43]? = true ∧ mk[51]? = mk[43]? ∧
    (mk.drop 26).take 2 = ["משונה","במעשיה"] ∧ mk.drop 52 = ["משונה","במעשיו"]) := by
  refine ⟨by decide, ?_⟩
  decide

def alternatives := [jt[18]?, jt[22]?, jt[26]?]
theorem pronoun :
    identifies «zipporah» jt[1]? = true ∧
    [jt[17]?,jt[21]?,jt[25]?] = List.replicate 3 jt[8]? ∧
    alternatives.Nodup ∧
    alternatives.filter (identifies «moses») = [some "שֶׁלְּמֹשֶׁה."] := by decide

end Talmud.ZipporahReadings
