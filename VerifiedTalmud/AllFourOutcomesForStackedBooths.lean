import VerifiedTalmud.Catalog
/-! 9b:6–7, 9b:8, 9b:13. In Rav Pappa’s explanation of Rava, fix the properly lowered branches and sufficient valid covering. Compare allowing the arrangement initially with allowing it only after the event. Model Rabbi Yirmeya’s examples by shade majorities, assuming a usable upper level and no other disqualification. A lower roof without a shade majority can rely on the valid upper one. Take the four examples in order, reading both sides of the page. In the third example both roofs stand within the limit. Each pair of Boolean outcomes occurs. -/
namespace Talmud.AllFourOutcomesForStackedBooths
open Catalog

def paragraph6 : List String := ["הא", "נמי", "תנינא", "הדלה", "עליה", "את", "הגפן", "ואת", "הדלעת", "ואת", "הקיסוס", "וסיכך", "על", "גבן", "פסולה", "ואם", "היה", "סיכוך", "הרבה", "מהן", "או", "שקצצן", "כשרה"]
def paragraph7 : List String := ["היכי", "דמי", "אילימא", "בשלא", "חבטן", "הא", "קא", "מצטרף", "סכך", "פסול", "עם", "סכך", "כשר", "אלא", "לאו", "כשחבטן", "ושמע", "מינה", "דלא", "גזרינן", "מהו", "דתימא", "הני", "מילי", "בדיעבד", "אבל", "לכתחילה", "לא", "קמ\"ל:"]
def paragraph8 : List String := ["סוכה", "ע\"ג", "סוכה", "וכו':", "ת\"ר", "(ויקרא", "כג,", "מב)", "(בסוכות)", "תשבו", "ולא", "בסוכה", "שתחת", "הסוכה", "ולא", "בסוכה", "שתחת", "האילן", "ולא", "בסוכה", "שבתוך", "הבית"]
def paragraph13 : List String := ["פעמים", "שתחתונה", "כשרה", "והעליונה", "פסולה"]
def context9bp4 : List String := ["וכי", "חמתו", "מרובה", "מצלתו", "מאי", "הוי", "הא", "קא", "מצטרף", "סכך", "פסול", "בהדי", "סכך", "כשר", "אמר", "רב", "פפא", "בשחבטן"]
def context9bp2 : List String := ["גמ׳", "אמר", "רבא", "לא", "שנו", "אלא", "באילן", "שצלתו", "מרובה", "מחמתו", "אבל", "חמתו", "מרובה", "מצלתו", "כשרה"]
def context9bp10 : List String := ["אמר", "ר'", "ירמיה", "פעמים", "ששתיהן", "כשירות", "פעמים", "ששתיהן", "פסולות", "פעמים", "שתחתונה", "כשרה", "והעליונה", "פסולה", "פעמים", "שתחתונה", "פסולה", "והעליונה", "כשרה"]
def context9bp11 : List String := ["פעמים", "ששתיהן", "כשירות", "היכי", "דמי", "כגון", "שתחתונה", "חמתה", "מרובה", "מצלתה", "והעליונה", "צלתה", "מרובה", "מחמתה", "וקיימא", "עליונה", "בתוך", "עשרים"]
def context9bp12 : List String := ["פעמים", "ששתיהן", "פסולות", "היכי", "דמי", "כגון", "דתרוייהו", "צלתן", "מרובה", "מחמתן", "וקיימא", "עליונה", "למעלה", "מעשרים", "אמה"]
def context10ap1 : List String := ["היכי", "דמי", "כגון", "שהתחתונה", "צלתה", "מרובה", "מחמתה", "ועליונה", "חמתה", "מרובה", "מצלתה", "וקיימי", "תרוייהו", "בתוך", "עשרים"]
def context10ap2 : List String := ["ופעמים", "שהעליונה", "כשרה", "ותחתונה", "פסולה", "ה\"ד", "כגון", "דתרוייהו", "צלתן", "מרובה", "מחמתן", "וקיימא", "עליונה", "בתוך", "עשרים"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph13

def stacked (lower upper inRange : Bool) :=
  (if upper then (!lower && inRange) else lower, upper && inRange)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context9bp4.drop 14).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rava» then decide ((context9bp2.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yirmeyah» then decide ((context9bp10.drop 0).take 3 = ["אמר", "ר'", "ירמיה"]) else
  false

theorem loweredPlants (fit already : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 8 = ["ואם", "היה", "סיכוך", "הרבה", "מהן", "או", "שקצצן", "כשרה"] ∧
     (words.drop 43).take 8 = ["מהו", "דתימא", "הני", "מילי", "בדיעבד", "אבל", "לכתחילה", "לא"]) ∧
    ((fit && already) ≠ fit ↔ fit = true ∧ already = false) := by
  refine ⟨by decide, ?_⟩
  cases fit <;> cases already <;> decide

theorem whenBothCanWork (l u h : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (context9bp11.drop 6).take 8 = ["שתחתונה", "חמתה", "מרובה", "מצלתה", "והעליונה", "צלתה", "מרובה", "מחמתה"] ∧
     (context9bp12.drop 6).take 4 = ["דתרוייהו", "צלתן", "מרובה", "מחמתן"] ∧
     (words.drop 62).take 4 = ["ולא", "בסוכה", "שתחת", "הסוכה"] ∧
     (words.drop 66).take 4 = ["ולא", "בסוכה", "שתחת", "האילן"]) ∧
    (stacked l u h = (true,true) ↔ l = false ∧ u = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> cases h <;> decide

theorem completeTable :
    (inPassage «rabbi-yirmeyah» = true ∧
     (context10ap1.drop 3).take 8 = ["שהתחתונה", "צלתה", "מרובה", "מחמתה", "ועליונה", "חמתה", "מרובה", "מצלתה"] ∧
     (context10ap2.drop 6).take 9 = ["כגון", "דתרוייהו", "צלתן", "מרובה", "מחמתן", "וקיימא", "עליונה", "בתוך", "עשרים"] ∧
     (words.drop 74).take 5 = ["פעמים", "שתחתונה", "כשרה", "והעליונה", "פסולה"]) ∧
    ([stacked false true true,stacked true true false,stacked true false true,stacked true true true] = [(true,true),(false,false),(true,false),(false,true)]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllFourOutcomesForStackedBooths
