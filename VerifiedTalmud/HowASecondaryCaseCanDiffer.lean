import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.TheNorthForSlaughterAndReceipt
/-! 49a:2, 49a:3–4, 49a:5–6, 49a:7, 49a:8–10, 49a:11–12, 49a:13–15, 49a:16–17. In Mar Zutra’s example, distinguish a ruling against redemption from inability to transfer sanctity to the price. Under the proposed explanation, weak transfer capacity alone can prevent redemption. Use the passage’s distinction between starting from an already sacred source and starting from the unconsecrated. Restrict the comparison to the permanent blemish in the question. In this comparison require the additional peace-offering rites in the off-season case. Classifying both as current paschal offerings would lose that distinction. Reuse the distinction between prescription and indispensable location. In this reading the burnt offering must remain in its assigned place. Compare requirements on slaughter and receipt with the further position of the person receiving the blood. Model the rule about a case singled out for a novel law. Without explicit return it can no longer inherit the general rule directly. Hold the exceptional ear, thumb and toe applications fixed. Once the comparison restores the altar duties, both blood and portions are required. Before the reply of complete restoration, distinguish using the special case to teach its class from using the class to teach the special case. A direct outward route removes the need for a separate general prescription. -/
namespace Talmud.HowASecondaryCaseCanDiffer
open Catalog

def paragraph2 : List String := ["התם", "לא", "אלימא", "קדושתיה", "למיתפס", "פדיוניה"]
def paragraph3 : List String := ["והרי", "תמורה", "דאילו", "קדשים", "לא", "חיילי", "על", "בעל", "מום", "קבוע", "ואילו", "איהי", "חיילא"]
def paragraph4 : List String := ["תמורה", "מכח", "קדשים", "קא", "אתיא", "וקדשים", "מכח", "חולין", "קאתי"]
def paragraph5 : List String := ["הרי", "פסח", "דהוא", "אינו", "טעון", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק", "ואילו", "מותר", "דידיה", "טעון", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"]
def paragraph6 : List String := ["פסח", "בשאר", "ימות", "השנה", "שלמים", "הוא"]
def paragraph7 : List String := ["ואיבעית", "אימא", "אמר", "קרא", "העולה", "במקומה", "תהא"]
def paragraph8 : List String := ["אשם", "מנלן", "דבעי", "צפון", "דכתיב", "(ויקרא", "ז,", "ב)", "במקום", "אשר", "ישחטו", "את", "העולה", "ישחטו", "את", "האשם"]
def paragraph9 : List String := ["אשכחן", "שחיטה", "קבלה", "מנא", "לן", "ואת", "דמו", "יזרוק", "קבול", "דמו", "נמי", "בצפון"]
def paragraph10 : List String := ["מקבל", "עצמו", "מנא", "לן", "דמו", "ואת", "דמו"]
def paragraph11 : List String := ["אשכחן", "למצוה", "לעכב", "מנא", "לן", "קרא", "אחרינא", "כתיב", "(ויקרא", "יד,", "יג)", "ושחט", "את", "הכבש"]
def paragraph12 : List String := ["והאי", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדתניא", "דבר", "שהיה", "בכלל", "ויצא", "לידון", "בדבר", "החדש", "אי", "אתה", "רשאי", "להחזירו", "לכללו", "עד", "שיחזירנו", "הכתוב", "לכללו", "בפירוש"]
def paragraph13 : List String := ["כיצד", "(ויקרא", "יד,", "יג)", "ושחט", "את", "הכבש", "במקום", "אשר", "ישחט", "את", "החטאת", "ואת", "העולה", "במקום", "הקדש", "כי", "כחטאת", "האשם", "הוא", "וגו'", "שאין", "ת\"ל", "כחטאת", "האשם", "מה", "ת\"ל", "כחטאת", "האשם"]
def paragraph14 : List String := ["לפי", "שיצא", "אשם", "מצורע", "לידון", "בדבר", "החדש", "בבוהן", "יד", "ובוהן", "רגל", "ואזן", "ימנית", "יכול", "לא", "יהא", "טעון", "מתן", "דמים", "ואימורין", "לגבי", "מזבח"]
def paragraph15 : List String := ["תלמוד", "לומר", "כחטאת", "האשם", "הוא", "מה", "חטאת", "טעונה", "מתן", "דמים", "ואימורין", "לגבי", "מזבח", "אף", "אשם", "מצורע", "טעון", "מתן", "דמים", "ואימורין", "לגבי", "מזבח"]
def paragraph16 : List String := ["אם", "כן", "נכתוב", "בהאי", "ולא", "נכתוב", "בהאי"]
def paragraph17 : List String := ["הניחא", "אי", "סבירא", "לן", "יצא", "לידון", "בדבר", "החדש", "איהו", "הוא", "דלא", "גמר", "מכללו"]
def context48bp28 : List String := ["אמר", "ליה", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "ולא"]
def context49ap1 : List String := ["והרי", "מעשר", "דהוא", "נפדה", "ואילו", "לקוח", "בכסף", "מעשר", "אינו", "נפדה", "דתנן", "הלקוח", "בכסף", "מעשר", "שנטמא", "יפדה", "ר'", "יהודה", "אומר", "יקבר", "(נטמא", "אין", "לא", "נטמא", "לא)"]
def context48bp27 : List String := ["אמר", "רבינא", "הא", "קשיא", "ליה", "לרב", "אדא", "בר", "אהבה", "כלום", "מצינו", "טפל", "חמור", "מן", "העיקר"]
def context49bp1 : List String := ["אבל", "כללו", "גמר", "מיניה", "(לצפון)", "שפיר", "אלא", "אי", "סבירא", "לן", "דלא", "הוא", "גמר", "מכללו", "ולא", "כללו", "גמר", "מיניה", "האי", "לגופיה", "איצטריך"]
def context49bp2 : List String := ["כיון", "דאהדריה", "אהדריה"]
def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17

open TheNorthForSlaughterAndReceipt
def impose (already blemish : Bool) := already || !blemish
def restored (unusual explicitReturn : Bool) := !unusual || explicitReturn

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-mari» then decide ((context48bp28.drop 2).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context49ap1.drop 17).take 3 = ["יהודה", "אומר", "יקבר"]) else
  false

theorem purchasedWithTithe (allowed capable : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context48bp27.drop 9).take 6 = ["כלום", "מצינו", "טפל", "חמור", "מן", "העיקר"] ∧
     (words.drop 1).take 5 = ["לא", "אלימא", "קדושתיה", "למיתפס", "פדיוניה"]) ∧
    ((allowed && capable) ≠ allowed ↔ allowed = true ∧ capable = false) := by
  refine ⟨by decide, ?_⟩
  cases allowed <;> cases capable <;> decide

theorem substitution (b : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 12).take 7 = ["על", "בעל", "מום", "קבוע", "ואילו", "איהי", "חיילא"] ∧
     (words.drop 19).take 5 = ["תמורה", "מכח", "קדשים", "קא", "אתיא"]) ∧
    (impose true b ≠ impose false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem paschalSurplus (offSeason peaceRites : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 39).take 8 = ["מותר", "דידיה", "טעון", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"] ∧
     (words.drop 47).take 6 = ["פסח", "בשאר", "ימות", "השנה", "שלמים", "הוא"]) ∧
    ((offSeason && peaceRites) ≠ false ↔ offSeason = true ∧ peaceRites = true) := by
  refine ⟨by decide, ?_⟩
  cases offSeason <;> cases peaceRites <;> decide

theorem directText (n : Bool) :
    ((words.drop 57).take 3 = ["העולה", "במקומה", "תהא"]) ∧
    (invalid n true = false ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem threeLocations (s r c : Bool) :
    ((words.drop 73).take 3 = ["ישחטו", "את", "האשם"] ∧
     (words.drop 84).take 4 = ["קבול", "דמו", "נמי", "בצפון"] ∧
     (words.drop 88).take 4 = ["מקבל", "עצמו", "מנא", "לן"]) ∧
    (requirement s r c ≠ (s && r) ↔ s = true ∧ r = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> cases c <;> decide

theorem specialCase (u e : Bool) :
    ((words.drop 100).take 3 = ["קרא", "אחרינא", "כתיב"] ∧
     (words.drop 129).take 5 = ["עד", "שיחזירנו", "הכתוב", "לכללו", "בפירוש"]) ∧
    (restored u e = false ↔ u = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases e <;> decide

theorem earThumbAndToe (blood portions : Bool) :
    ((words.drop 159).take 4 = ["מה", "ת\"ל", "כחטאת", "האשם"] ∧
     (words.drop 170).take 6 = ["בבוהן", "יד", "ובוהן", "רגל", "ואזן", "ימנית"] ∧
     (words.drop 198).take 9 = ["אף", "אשם", "מצורע", "טעון", "מתן", "דמים", "ואימורין", "לגבי", "מזבח"]) ∧
    ((restored true true && blood && portions) = true ↔ blood = true ∧ portions = true) := by
  refine ⟨by decide, ?_⟩
  cases blood <;> cases portions <;> decide

theorem directionOfLearning (outward fullReturn : Bool) :
    ((context49bp1.drop 0).take 4 = ["אבל", "כללו", "גמר", "מיניה"] ∧
     (context49bp2.drop 0).take 3 = ["כיון", "דאהדריה", "אהדריה"] ∧
     (words.drop 209).take 5 = ["נכתוב", "בהאי", "ולא", "נכתוב", "בהאי"] ∧
     (words.drop 222).take 5 = ["איהו", "הוא", "דלא", "גמר", "מכללו"]) ∧
    ((outward || fullReturn) ≠ fullReturn ↔ outward = true ∧ fullReturn = false) := by
  refine ⟨by decide, ?_⟩
  cases outward <;> cases fullReturn <;> decide

end Talmud.HowASecondaryCaseCanDiffer
