import VerifiedTalmud.Catalog
/-! 46a:3, 46a:5, 46a:10–11. The comparison assigns the stronger safeguard to the case of stronger temptation. Keep separate the prior discussion by Ameimar of releasing a vow, illustrated by Rav Aḥa and Ravina’s case of the teacher. Use paternal priority for inheritance and the applicable maternal opening for redemption. Once parentage is established each pair of input values yields its own combination. Rabbi Meir and Rabbi Yosei HaGelili discuss which births count in particular cases. Take the redemption test as met, leaving aside the separate mixed-birth examples. A father with previous sons defeats priority directly. Unproved paternity defeats the claim to a double portion even if priority is possible. -/
namespace Talmud.UndertakingsAndTwoFirstbornTests
open Catalog

def paragraph3 : List String := ["והמטמא", "למתים", "כו':", "מאי", "שנא", "הכא", "דסגי", "ליה", "בקבלה", "ומאי", "שנא", "התם", "דמדרינן", "ליה", "התם", "יצרו", "תקפו:"]
def paragraph5 : List String := ["מתני׳", "יש", "בכור", "לנחלה", "ואינו", "בכור", "לכהן", "בכור", "לכהן", "ואינו", "בכור", "לנחלה", "בכור", "לנחלה", "ולכהן", "ויש", "שאינו", "בכור", "לא", "לנחלה", "ולא", "לכהן"]
def paragraph10 : List String := ["מי", "שהיו", "לו", "בנים", "ונשא", "אשה", "שלא", "ילדה", "נתגיירה", "מעוברת", "נשתחררה", "מעוברת"]
def paragraph11 : List String := ["וילדה", "היא", "וכהנת", "היא", "ולויה", "היא", "ואשה", "שכבר", "ילדה", "וכן", "מי", "שלא", "שהתה", "לאחר", "בעלה", "שלשה", "חדשים", "ונשאת", "וילדה", "ואינו", "ידוע", "אם", "בן", "תשעה", "לראשון", "אם", "בן", "שבעה", "לאחרון", "בכור", "לכהן", "ואינו", "בכור", "לנחלה:"]
def context46ap2 : List String := ["אמר", "אמימר", "הלכתא", "אפי'", "למ\"ד", "נדר", "שהודר", "ברבים", "יש", "לו", "הפרה", "על", "דעת", "הרבים", "אין", "לו", "הפרה", "וה\"מ", "לדבר", "הרשות", "אבל", "לדבר", "מצוה", "יש", "לו", "הפרה", "כי", "ההוא", "דמקרי", "דרדקי", "אדריה", "רב", "אחא", "דקא", "פשע", "בינוקי", "ואהדריה", "רבינא", "דלא", "אשכח", "דהוה", "דייק", "כוותיה:"]
def context46ap6 : List String := ["איזהו", "בכור", "לנחלה", "ואינו", "בכור", "לכהן", "הבא", "אחר", "נפלים", "אע\"פ", "שיצא", "את", "ראשו", "חי", "ובן", "תשעה", "שיצא", "ראשו", "מת", "המפלת", "כמין", "בהמה", "חיה", "ועוף", "דברי", "רבי", "מאיר"]
def context46ap9 : List String := ["רבי", "יוסי", "הגלילי", "אומר", "בכור", "לנחלה", "ולכהן", "שנאמר", "(שמות", "יג,", "יב)", "פטר", "רחם", "בישראל", "עד", "שיפטרו", "רחם", "מישראל"]
def context46ap8 : List String := ["מי", "שלא", "היו", "לו", "בנים", "ונשא", "אשה", "שכבר", "ילדה", "עודה", "שפחה", "ונשתחררה", "עודה", "עובדת", "כוכבים", "ונתגיירה", "משבאת", "לישראל", "ילדה", "בכור", "לנחלה", "ואין", "בכור", "לכהן"]
def words : List String := paragraph3 ++ paragraph5 ++ paragraph10 ++ paragraph11

def sufficient (strongIncentive vow : Bool) := !strongIncentive || vow
def rights (fatherFirst maternalOpening paternityProven : Bool) :=
  (fatherFirst && paternityProven, maternalOpening)

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((context46ap2.drop 0).take 2 = ["אמר", "אמימר"]) else
  if p = «rav-aha» then decide ((context46ap2.drop 31).take 2 = ["רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((context46ap2.drop 37).take 1 = ["רבינא"]) else
  if p = «rabbi-meir» then decide ((context46ap6.drop 24).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-yose-hagelili» then decide ((context46ap9.drop 0).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem undertaking (strong : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 6 = ["מאי", "שנא", "הכא", "דסגי", "ליה", "בקבלה"] ∧
     (words.drop 14).take 3 = ["התם", "יצרו", "תקפו:"]) ∧
    (sufficient strong true ≠ sufficient strong false ↔ strong = true) := by
  refine ⟨by decide, ?_⟩
  cases strong <;> decide

theorem four (paternal maternal : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (context46ap8.drop 0).take 9 = ["מי", "שלא", "היו", "לו", "בנים", "ונשא", "אשה", "שכבר", "ילדה"] ∧
     (words.drop 18).take 6 = ["יש", "בכור", "לנחלה", "ואינו", "בכור", "לכהן"] ∧
     (words.drop 24).take 5 = ["בכור", "לכהן", "ואינו", "בכור", "לנחלה"] ∧
     (words.drop 29).take 10 = ["בכור", "לנחלה", "ולכהן", "ויש", "שאינו", "בכור", "לא", "לנחלה", "ולא", "לכהן"]) ∧
    (rights paternal maternal true = (paternal,maternal) ∧ rights paternal maternal true ≠ rights maternal (!paternal) true) := by
  refine ⟨by decide, ?_⟩
  cases paternal <;> cases maternal <;> decide

theorem proofOfPriority (possible : Bool) :
    ((words.drop 39).take 8 = ["מי", "שהיו", "לו", "בנים", "ונשא", "אשה", "שלא", "ילדה"] ∧
     (words.drop 70).take 10 = ["ואינו", "ידוע", "אם", "בן", "תשעה", "לראשון", "אם", "בן", "שבעה", "לאחרון"]) ∧
    (rights false true true = rights possible true false ∧ rights possible true false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  cases possible <;> decide

end Talmud.UndertakingsAndTwoFirstbornTests
