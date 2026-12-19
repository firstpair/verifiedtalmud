import VerifiedTalmud.Catalog
/-! 57a:1, 57a:4, 57a:5, 57a:19–21. Take the verse as establishing a base requirement for the obligatory burnt offering. The common verb then has a requirement to transfer. Vary whether two parallel texts teach elsewhere. On either account the third instance blocks generalization of the surrounding placements. Take the two daytime periods of the peace offering with the intervening night. This matches Rabbi Tarfon’s answer in the ensuing exchange with Rabbi Yosei HaGelili. Repeat each animal’s one upper and seven lower placements at both locations. Count only these series of bull and goat blood. -/
namespace Talmud.FoundationAndSprinklingCounts
open Catalog

def paragraph1 : List String := ["ועולה", "גופה", "מנלן", "דכתיב", "(ויקרא", "ד,", "ז)", "אל", "יסוד", "מזבח", "העולה", "למד", "על", "עולת", "חובה", "שטעונה", "יסוד"]
def paragraph4 : List String := ["הניחא", "למ\"ד", "אין", "מלמדין", "אלא", "למ\"ד", "מלמדין", "מאי", "איכא", "למימר", "הוי", "אשם", "שלשה", "ושלשה", "ודאי", "אין", "מלמדין:"]
def paragraph5 : List String := ["הבכור", "נאכל", "לכהנים:", "ת\"ר", "מנין", "לבכור", "שנאכל", "לשני", "ימים", "ולילה", "שנאמר", "(במדבר", "יח,", "יח)", "ובשרם", "יהיה", "לך", "כחזה", "התנופה", "וכשוק", "הימין", "הקישו", "הכתוב", "לחזה", "ושוק", "של", "שלמים", "מה", "שלמים", "נאכלין", "לשני", "ימים", "ולילה", "אחד", "אף", "בכור", "נאכל", "לשני", "ימים", "ולילה", "אחד"]
def paragraph19 : List String := ["כשם", "שמזה", "לפני", "ולפנים", "אחת", "למעלה", "ושבע", "למטה", "מדם", "הפר", "כך", "מזה", "בהיכל"]
def paragraph20 : List String := ["וכשם", "שלפני", "ולפנים", "אחת", "למעלה", "ושבע", "למטה", "מדם", "השעיר", "כך", "מזה", "בהיכל"]
def paragraph21 : List String := ["אלא", "למ\"ד", "הוי", "היקש", "מאי", "איכא", "למימר", "מקומות", "הוא", "דגמרי", "מהדדי"]

def words : List String := paragraph1 ++ paragraph4 ++ paragraph5 ++ paragraph19 ++ paragraph20 ++ paragraph21
def context56bp13 : List String := ["כנגד", "היסוד", "מנא", "לן", "א\"ר", "אליעזר", "אתיא", "זריקה", "זריקה", "מעולה"]
def context57ap3 : List String := ["אמר", "אביי", "למה", "לי", "למכתב", "(ויקרא", "א,", "ה)", "סביב", "בעולה", "סביב", "בחטאת", "הוו", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]
def context57ap6 : List String := ["וזו", "שאלה", "נשאלה", "לפני", "חכמים", "בכרם", "ביבנה", "בכור", "לכמה", "נאכל", "נענה", "ר\"ט", "ואמר", "לשני", "ימים", "ולילה", "אחד"]
def context57ap7 : List String := ["היה", "שם", "תלמיד", "אחד", "שבא", "לבית", "המדרש", "לפני", "חכמים", "תחלה", "ור'", "יוסי", "הגלילי", "שמו", "אמר", "לו", "רבי", "מנין", "לך", "אמר", "לו", "בני", "שלמים", "קדשים", "קלים", "ובכור", "קדשים", "קלים", "מה", "שלמים", "נאכלין", "לשני", "ימים", "ולילה", "אחד", "אף", "בכור", "נאכל", "לשני", "ימים", "ולילה", "אחד"]
def derivedBase (source link : Bool) := source && link
def generalizes (twoTeach : Bool) (count : Nat) := decide (count < 2) || (twoTeach && count == 2)
def portions (days : Nat) := (days,days-1)
def series (animals locations : Nat) := animals * locations * (1+7)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context56bp13.drop 4).take 6 = ["א\"ר", "אליעזר", "אתיא", "זריקה", "זריקה", "מעולה"]) else
  if p = «abaye» then decide ((context57ap3.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-tarfon» then decide ((context57ap6.drop 10).take 7 = ["נענה", "ר\"ט", "ואמר", "לשני", "ימים", "ולילה", "אחד"]) else
  if p = «rabbi-yose-hagelili» then decide ((context57ap7.drop 10).take 4 = ["ור'", "יוסי", "הגלילי", "שמו"]) else
  false

theorem base  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 4 = ["אל", "יסוד", "מזבח", "העולה"]) ∧
    (derivedBase true true ≠ derivedBase false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem thirdText (two : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 27).take 7 = ["הוי", "אשם", "שלשה", "ושלשה", "ודאי", "אין", "מלמדין:"]) ∧
    (generalizes two 2 = two ∧ generalizes two 3 = false) := by
  refine ⟨by decide, ?_⟩
  cases two <;> decide

theorem twoDays  :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 55).take 6 = ["הקישו", "הכתוב", "לחזה", "ושוק", "של", "שלמים"]) ∧
    (portions 2 = (2,1)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem twoPlaces  :
    ((words.drop 79).take 6 = ["אחת", "למעלה", "ושבע", "למטה", "מדם", "הפר"] ∧
     (words.drop 91).take 6 = ["אחת", "למעלה", "ושבע", "למטה", "מדם", "השעיר"] ∧
     (words.drop 107).take 4 = ["מקומות", "הוא", "דגמרי", "מהדדי"]) ∧
    (series 2 1 = 16 ∧ series 2 2 = 32) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundationAndSprinklingCounts
