import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 18a:14, 18a:18, 18a:21–22, 18a:27, 18a:30. Treat spontaneous translation from a different text as reading from memory. Written agreement is necessary even with a language concession, as illustrated by Rabbi Aḥa’s report of Rabbi Elazar on Greek. In the general rule compare a matching readership with a nonmatching readership. Assume no blanket language concession at this stage. Rav and Shmuel invoke Rabban Shimon ben Gamliel’s treatment of other books. Explicitly applying it here changes only a written Greek reading for someone outside the matching language group. The maidservant of Rabbi Yehuda HaNasi supplies a usage for turning something over repeatedly. Model two orientations by an ordered pair. One turn reverses distinguishable ends, and two restore them. This illustrates the gloss only. Hold order fixed. Rabbi Mona reports Rabbi Yehuda’s qualification, endorsed here by Rav Yosef. Use time to read the entire scroll as the threshold even near the end. The unqualified ruling permits interruptions. -/
namespace Talmud.LanguageAndIntervalsOfTheScroll
open Catalog

def paragraph14 : List String := ["קראה", "תרגום", "לא", "יצא", "וכו':", "היכי", "דמי", "אילימא", "דכתיבה", "מקרא", "וקרי", "לה", "תרגום", "היינו", "על", "פה", "לא", "צריכא", "דכתיבה", "תרגום", "וקרי", "לה", "תרגום:"]
def paragraph18 : List String := ["מיתיבי", "קראה", "גיפטית", "עברית", "עילמית", "מדית", "יוונית", "לא", "יצא"]
def paragraph21 : List String := ["והא", "קתני", "יוונית", "ליוונים", "אין", "לכולי", "עלמא", "לא", "אינהו", "דאמור", "כרשב\"ג", "דתנן", "רשב\"ג", "אומר", "אף", "ספרים", "לא", "התירו", "שיכתבו", "אלא", "יוונית"]
def paragraph22 : List String := ["ולימרו", "הלכה", "כרשב\"ג", "אי", "אמרי", "הלכה", "כרשב\"ג", "הוה", "אמינא", "הני", "מילי", "שאר", "ספרים", "אבל", "מגילה", "דכתיב", "בה", "ככתבם", "אימא", "לא", "קמ\"ל:"]
def paragraph27 : List String := ["לא", "הוו", "ידעי", "רבנן", "מאי", "(משלי", "ד,", "ח)", "סלסלה", "ותרוממך", "שמעוה", "לאמתא", "דבי", "רבי", "דהוות", "אמרה", "לההוא", "גברא", "דהוה", "מהפך", "במזייה", "אמרה", "ליה", "עד", "מתי", "אתה", "מסלסל", "בשערך"]
def paragraph30 : List String := ["ת\"ר", "קראה", "סירוגין", "יצא"]
def context18ap16 : List String := ["היכי", "דמי", "אילימא", "דכתיבה", "אשורית", "וקרי", "לה", "יוונית", "היינו", "על", "פה", "א\"ר", "אחא", "א\"ר", "אלעזר", "שכתובה", "בלעז", "יוונית"]
def context18ap20 : List String := ["אי", "הכי", "רב", "ושמואל", "אמאי", "מוקמי", "לה", "למתני'", "בלעז", "יוונית", "לוקמה", "בכל", "לעז", "[אלא", "מתניתין", "כברייתא]", "וכי", "איתמר", "דרב", "ושמואל", "בעלמא", "איתמר", "רב", "ושמואל", "דאמרי", "תרוייהו", "לעז", "יווני", "לכל", "כשר"]
def context18bp1 : List String := ["סירוסין", "לא", "יצא", "ר'", "מונא", "אומר", "משום", "רבי", "יהודה", "אף", "בסירוגין", "אם", "שהה", "כדי", "לגמור", "את", "כולה", "חוזר", "לראש", "אמר", "רב", "יוסף", "הלכה", "כר'", "מונא", "שאמר", "משום", "ר'", "יהודה"]
def context18ap19 : List String := ["הא", "לא", "דמיא", "אלא", "להא", "גיפטית", "לגיפטים", "עברית", "לעברים", "עילמית", "לעילמים", "יוונית", "ליוונים", "יצא"]
def context18bp2 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "כדי", "לגמור", "את", "כולה", "מהיכא", "דקאי", "לסיפא", "או", "דלמא", "מרישא", "לסיפא", "א\"ל", "מרישא", "לסיפא", "דא\"כ", "נתת", "דבריך", "לשיעורין"]
def words : List String := paragraph14 ++ paragraph18 ++ paragraph21 ++ paragraph22 ++ paragraph27 ++ paragraph30

def foreignReading (written understands greek allGreek : Bool) :=
  written && (understands || (greek && allGreek))
def turn (a b : Nat) := (b,a)
def accepts (ordered : Bool) (pause fullTime : Nat) :=
  ordered = true ∧ pause < fullTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-megillah-greek» then decide ((context18ap16.drop 11).take 2 = ["א\"ר", "אחא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context18ap16.drop 13).take 5 = ["א\"ר", "אלעזר", "שכתובה", "בלעז", "יוונית"]) else
  if p = «rav» then decide ((context18ap20.drop 0).take 3 = ["אי", "הכי", "רב"]) else
  if p = «shmuel-(amora)» then decide ((context18ap20.drop 3).take 2 = ["ושמואל", "אמאי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 42).take 2 = ["כרשב\"ג", "דתנן"]) else
  if p = «rabi» then decide ((words.drop 86).take 2 = ["דבי", "רבי"]) else
  if p = «maidservant-of-rabbi-lexicon» then decide ((words.drop 84).take 2 = ["שמעוה", "לאמתא"]) else
  if p = «rabbi-mona-shabbat» then decide ((context18bp1.drop 4).take 2 = ["מונא", "אומר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context18bp1.drop 6).take 3 = ["משום", "רבי", "יהודה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context18bp1.drop 19).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem writing (w g a : Bool) :
    (inPassage «rabbi-aha-megillah-greek» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 8 = ["דכתיבה", "מקרא", "וקרי", "לה", "תרגום", "היינו", "על", "פה"] ∧
     (words.drop 18).take 5 = ["דכתיבה", "תרגום", "וקרי", "לה", "תרגום:"]) ∧
    (foreignReading w true g a = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases g <;> cases a <;> decide

theorem listeners (w g : Bool) :
    ((context18ap19.drop 5).take 4 = ["גיפטית", "לגיפטים", "עברית", "לעברים"] ∧
     (words.drop 24).take 8 = ["קראה", "גיפטית", "עברית", "עילמית", "מדית", "יוונית", "לא", "יצא"]) ∧
    (foreignReading w true g false ≠ foreignReading w false g false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases g <;> decide

theorem greek (w u g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context18ap20.drop 26).take 4 = ["לעז", "יווני", "לכל", "כשר"] ∧
     (words.drop 40).take 3 = ["אינהו", "דאמור", "כרשב\"ג"] ∧
     (words.drop 66).take 8 = ["אבל", "מגילה", "דכתיב", "בה", "ככתבם", "אימא", "לא", "קמ\"ל:"]) ∧
    (foreignReading w u g true ≠ foreignReading w u g false ↔ w = true ∧ g = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases u <;> cases g <;> decide

theorem wordUse (a b : Nat) :
    (inPassage «maidservant-of-rabbi-lexicon» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 82).take 2 = ["סלסלה", "ותרוממך"] ∧
     (words.drop 97).take 5 = ["עד", "מתי", "אתה", "מסלסל", "בשערך"]) ∧
    (turn b a = (a,b) ∧ (turn a b ≠ (a,b) ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  simp [turn] <;> omega

theorem pauses (gap total : Nat) :
    (inPassage «rabbi-mona-shabbat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (context18bp2.drop 13).take 2 = ["מרישא", "לסיפא"] ∧
     (words.drop 103).take 3 = ["קראה", "סירוגין", "יצא"]) ∧
    ((¬ accepts true gap total) ↔ total ≤ gap) := by
  refine ⟨by decide, ?_⟩
  simp [accepts]

end Talmud.LanguageAndIntervalsOfTheScroll
