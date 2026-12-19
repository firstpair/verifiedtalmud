import VerifiedTalmud.Catalog
/-! 91a:1, 91a:4, 91a:5–7, 91a:8–10, 91a:11–13, 91a:14, 91a:17, 91a:18–19, 91a:20–21, 91a:25–26, 91a:27–28. In the proposed reading put to Rabbi Yonatan, requiring both classes differs from allowing either precisely when only one is supplied. The extra teaching removes the proposed restriction to an express specification. A single class suffices for this choice. Represent each offering by the kinds of bread and whether libations are needed. Compare the nazirite’s ram with the thanksgiving offering. The firstborn, tithe and Passover examples have a prior obligation. Test the difference between the proposed and narrowed conditions. Use the stated classification of offspring, substitutions and the redirected offerings after the change of status. Evaluate sin and prior obligation at the stage of the offering under discussion. The distinction that fits Rabbi Yoshiya’s reading allows either on its own to trigger the requirement. Use the first field for burnt versus peace offering and the second for vow versus gift. Count one set of libations per offering. Neither two burnt offerings nor two peace offerings can share a single set in the vow and gift case. Even matching kind and mode of undertaking leave two physical offerings. The meal offering accompanies the sacrifices. Count the three listed animal offerings against the three tenths, without deriving the wine rule from the flour alone. Order the three terms as burnt offering, sacrifice, or for a sacrifice. The following challenge asks why sacrifice alone could not cover the last two. -/
namespace Talmud.MultiplicityOfLibations
open Catalog

def paragraph1 : List String := ["הואיל", "וכתיב", "ומן", "הצאן", "כמאן", "דכתיב", "יחדו", "דמי"]
def paragraph4 : List String := ["ואידך", "איצטריך", "סלקא", "דעתך", "אמינא", "הני", "מילי", "במפרש", "אבל", "בסתמא", "לייתי", "מתרוייהו", "קמ\"ל"]
def paragraph5 : List String := ["אמר", "מר", "תודה", "מנין", "תלמוד", "לאמר", "או", "זבח", "אטו", "תודה", "לאו", "זבח", "הוא", "איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "ואיכא", "לחם", "בהדה", "לא", "תיבעי", "נסכים"]
def paragraph6 : List String := ["ומאי", "שנא", "מאיל", "נזיר", "דאיכא", "בהדיה", "לחם", "ובעי", "נסכים"]
def paragraph7 : List String := ["סלקא", "דעתך", "אמינא", "התם", "שני", "מינין", "הכא", "ארבעת", "מינין", "קמ\"ל"]
def paragraph8 : List String := ["ולכתוב", "רחמנא", "(במדבר", "טו,", "ג)", "לפלא", "נדר", "או", "לנדבה", "ולא", "בעי", "עולה"]
def paragraph9 : List String := ["אי", "לא", "כתב", "רחמנא", "עולה", "הוה", "אמינא", "ועשיתם", "אשה", "לה'", "כלל", "לפלא", "נדר", "או", "לנדבה", "פרט", "לריח", "ניחוח", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "דבר", "שאינו", "בא", "על", "חטא", "אף", "כל", "שאין", "בא", "על", "חטא"]
def paragraph10 : List String := ["אוציא", "חטאת", "ואשם", "שהן", "באין", "על", "חטא", "אביא", "בכור", "ומעשר", "ופסח", "שאין", "באין", "על", "חטא", "תלמוד", "לאמר", "עולה"]
def paragraph11 : List String := ["השתא", "דכתיב", "עולה", "כלל", "ופרט", "מה", "מרבית", "ביה", "מה", "הפרט", "מפורש", "שאינו", "מחוייב", "ועומד", "אף", "כל", "שאינו", "מחוייב", "ועומד"]
def paragraph12 : List String := ["להביא", "ולדות", "קדשים", "ותמורתן", "ועולה", "הבאה", "מן", "המותרות"]
def paragraph13 : List String := ["ואשם", "שניתק", "לרעיה", "וכל", "הזבחים", "שנזבחו", "שלא", "לשמן"]
def paragraph14 : List String := ["והשתא", "דאמרת", "או", "לדרשא", "לפלא", "נדר", "או", "לנדבה", "למה", "לי", "לחלקם", "איצטריך", "סלקא", "דעתך", "אמינא", "עד", "דמייתי", "נדר", "ונדבה", "לא", "ליבעי", "נסכים", "קמ\"ל", "דאייתי", "נדר", "לחודיה", "ליבעי", "נסכים", "ואי", "אייתי", "נדבה", "לחודיה", "לייתי", "נסכים"]
def paragraph17 : List String := ["אבל", "היכא", "דקא", "מייתי", "עולה", "ושלמים", "בנדר", "אי", "נמי", "עולה", "ושלמים", "בנדבה", "שם", "נדר", "אחד", "ושם", "נדבה", "אחת", "היא", "ותיסגי", "ליה", "בנסכים", "דחד", "קמ\"ל", "או", "במועדיכם"]
def paragraph18 : List String := ["(במדבר", "טו,", "ח)", "וכי", "תעשה", "בן", "בקר", "עולה", "או", "זבח", "למה", "לי", "איצטריך", "סלקא", "דעתך", "אמינא", "הני", "מילי", "היכא", "דקא", "מייתי", "עולה", "ושלמים", "בנדר", "אי", "נמי", "עולה", "ושלמים", "בנדבה"]
def paragraph19 : List String := ["אבל", "היכא", "דקא", "מייתי", "שתי", "עולות", "חדא", "בנדר", "וחדא", "בנדבה", "אי", "נמי", "שני", "שלמים", "אחד", "בנדר", "ואחד", "בנדבה", "אימא", "שם", "שלמים", "אחת", "היא", "שם", "עולה", "אחת", "היא", "ותיסגי", "ליה", "בנסכים", "דחד", "קמ\"ל"]
def paragraph20 : List String := ["(במדבר", "טו,", "ח)", "לפלא", "נדר", "או", "שלמים", "למה", "לי", "סלקא", "דעתך", "אמינא", "הני", "מילי", "היכא", "דמייתי", "שתי", "עולות", "חדא", "בנדר", "וחדא", "בנדבה", "אי", "נמי", "שני", "שלמים", "חדא", "בנדר", "וחדא", "בנדבה"]
def paragraph21 : List String := ["אבל", "היכא", "דקא", "מייתי.", "שתי", "עולות", "בנדר", "ושתי", "עולות", "בנדבה", "אי", "נמי", "שני", "שלמים", "בנדר", "ושני", "שלמים", "בנדבה", "שם", "עולה", "אחד", "הוא", "ושם", "נדר", "אחד", "הוא", "ותיסגי", "ליה", "בנסכים", "דחד", "קמ\"ל"]
def paragraph25 : List String := ["אלא", "שחטאתו", "של", "מצורע", "ואשמו", "טעון", "נסכים:", "מנא", "הני", "מילי", "דתנו", "רבנן", "(ויקרא", "יד,", "י)", "ושלשה", "עשרונים", "סלת", "מנחה", "במנחה", "הבאה", "עם", "הזבח", "הכתוב", "מדבר"]
def paragraph26 : List String := ["אתה", "אומר", "במנחה", "הבאה", "עם", "הזבח", "או", "אינו", "אלא", "במנחה", "הבאה", "בפני", "עצמה", "כשהוא", "אומר", "(ויקרא", "יד,", "כ)", "והעלה", "הכהן", "את", "העולה", "ואת", "המנחה", "הוי", "אומר", "במנחה", "הבאה", "עם", "הזבח", "הכתוב", "מדבר"]
def paragraph27 : List String := ["ועדיין", "איני", "יודע", "אם", "טעונה", "נסכים", "ואם", "לאו", "תלמוד", "לאמר", "(במדבר", "טו,", "ה)", "ויין", "לנסך", "רביעית", "ההין", "תעשה", "על", "העולה", "או", "לזבח", "לכבש", "האחד", "עולה", "זו", "עולת", "מצורע", "זבח", "זו", "חטאת", "מצורע", "או", "לזבח", "זו", "אשם", "מצורע"]
def paragraph28 : List String := ["ותיפוק", "ליה", "תרוייהו", "מזבח"]

def words : List String := paragraph1 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph25 ++ paragraph26 ++ paragraph27 ++ paragraph28
def context90bp14 : List String := ["ורבי", "יונתן", "למה", "לי", "קרא", "האמר", "עד", "שיפרוט", "לך", "הכתוב", "יחדו"]
def context91ap15 : List String := ["הניחא", "לרבי", "יאשיה", "אלא", "לר'", "יונתן", "למה", "לי", "סלקא", "דעתך", "אמינא", "אייתי", "נדר", "לחודיה", "ליבעי", "נסכים", "אייתי", "נדבה", "לחודיה", "ליבעי", "נסכים", "אייתי", "נדר", "ונדבה", "תיסגי", "בנסכים", "דחד", "קמ\"ל"]
def context90bp15 : List String := ["איצטריך", "סלקא", "דעתך", "אמינא"]
def context91bp1 : List String := ["דאמר", "מר", "חטאת", "ואשם", "מנין", "תלמוד", "לומר", "זבח"]
def sufficient (both herd flock : Bool) := if both then herd && flock else herd || flock
def narrow (sin prior : Bool) := !(sin || prior)
def individual (vow gift : Bool) := vow || gift
def packages (animals : List (Bool × Bool)) := animals.length
def exceptions : List String := ["burnt","sin","guilt"]
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((context90bp14.drop 0).take 2 = ["ורבי", "יונתן"]) else
  if p = «rabbi-yoshiah» then decide ((context91ap15.drop 0).take 3 = ["הניחא", "לרבי", "יאשיה"]) else
  false

theorem andFlock (herd flock : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 0).take 8 = ["הואיל", "וכתיב", "ומן", "הצאן", "כמאן", "דכתיב", "יחדו", "דמי"]) ∧
    (((context90bp15.drop 0).take 4 = ["איצטריך", "סלקא", "דעתך", "אמינא"]) ∧ (sufficient true herd flock ≠ sufficient false herd flock ↔ herd ≠ flock)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases herd <;> cases flock <;> decide

theorem unspecified (one : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 13).take 7 = ["הני", "מילי", "במפרש", "אבל", "בסתמא", "לייתי", "מתרוייהו"]) ∧
    (sufficient false one (!one) = true) := by
  refine ⟨by decide, ?_⟩
  cases one <;> decide

theorem bread  :
    ((words.drop 38).take 4 = ["הואיל", "ואיכא", "לחם", "בהדה"] ∧
     (words.drop 47).take 7 = ["מאיל", "נזיר", "דאיכא", "בהדיה", "לחם", "ובעי", "נסכים"] ∧
     (words.drop 57).take 6 = ["התם", "שני", "מינין", "הכא", "ארבעת", "מינין"]) ∧
    ([(2,true),(4,true)].map Prod.snd = [true,true] ∧ 2 * 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem tooBroad (sin prior : Bool) :
    ((words.drop 73).take 3 = ["ולא", "בעי", "עולה"] ∧
     (words.drop 105).take 8 = ["מה", "הפרט", "מפורש", "דבר", "שאינו", "בא", "על", "חטא"] ∧
     (words.drop 126).take 4 = ["אביא", "בכור", "ומעשר", "ופסח"]) ∧
    ((!sin) ≠ narrow sin prior ↔ sin = false ∧ prior = true) := by
  refine ⟨by decide, ?_⟩
  cases sin <;> cases prior <;> decide

theorem narrowing (prior : Bool) :
    ((words.drop 145).take 6 = ["מה", "הפרט", "מפורש", "שאינו", "מחוייב", "ועומד"] ∧
     (words.drop 156).take 4 = ["להביא", "ולדות", "קדשים", "ותמורתן"] ∧
     (words.drop 164).take 3 = ["ואשם", "שניתק", "לרעיה"]) ∧
    (narrow false prior = true ↔ prior = false) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> decide

theorem separable (vow : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 194).take 6 = ["קמ\"ל", "דאייתי", "נדר", "לחודיה", "ליבעי", "נסכים"]) ∧
    (individual vow (!vow) = true) := by
  refine ⟨by decide, ?_⟩
  cases vow <;> decide

theorem oneOrigin (v : Bool) :
    ((words.drop 218).take 7 = ["שם", "נדר", "אחד", "ושם", "נדבה", "אחת", "היא"] ∧
     (words.drop 229).take 3 = ["קמ\"ל", "או", "במועדיכם"]) ∧
    (packages [(true,v),(false,v)] = 2) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem sameOffering (kind : Bool) :
    ((words.drop 235).take 7 = ["וכי", "תעשה", "בן", "בקר", "עולה", "או", "זבח"] ∧
     (words.drop 265).take 6 = ["שתי", "עולות", "חדא", "בנדר", "וחדא", "בנדבה"]) ∧
    (packages [(kind,true),(kind,false)] = 2) := by
  refine ⟨by decide, ?_⟩
  cases kind <;> decide

theorem sameBoth (kind v : Bool) :
    ((words.drop 296).take 6 = ["לפלא", "נדר", "או", "שלמים", "למה", "לי"] ∧
     (words.drop 327).take 6 = ["שתי", "עולות", "בנדר", "ושתי", "עולות", "בנדבה"]) ∧
    (packages [(kind,v),(kind,v)] = 2) := by
  refine ⟨by decide, ?_⟩
  cases kind <;> cases v <;> decide

theorem meal  :
    ((words.drop 369).take 4 = ["ושלשה", "עשרונים", "סלת", "מנחה"] ∧
     (words.drop 397).take 6 = ["והעלה", "הכהן", "את", "העולה", "ואת", "המנחה"]) ∧
    (exceptions.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem wine  :
    ((words.drop 435).take 13 = ["עולה", "זו", "עולת", "מצורע", "זבח", "זו", "חטאת", "מצורע", "או", "לזבח", "זו", "אשם", "מצורע"] ∧
     (words.drop 448).take 4 = ["ותיפוק", "ליה", "תרוייהו", "מזבח"]) ∧
    (((context91bp1.drop 2).take 6 = ["חטאת", "ואשם", "מנין", "תלמוד", "לומר", "זבח"]) ∧ (exceptions.drop 1 = ["sin","guilt"] ∧ exceptions.head? = some "burnt")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MultiplicityOfLibations
