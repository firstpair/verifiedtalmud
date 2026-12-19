import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 59b:8–13. The mishna is contrasted with Rabbi Ḥiyya’s account of household roles. In the two proposed constructions take the hand mill as direct grinding, the other as arranging for grinding. Represent compulsion and separate payment. The attempted reconciliation about the confirmed vow fails. After divorce both flags depend on recognition. The continuation contrasts three months via Rava and Rav Yirmeya bar Abba from Rav, thirty days from Shmuel, and fifty from Rabbi Yitzḥak citing Rabbi Yoḥanan, selected there by Rav Shimi bar Abaye. -/
namespace Talmud.GrindingAndRecognition
open Catalog

def paragraph8 : List String := ["גמ׳", "טוחנת", "ס\"ד", "אלא", "אימא", "מטחנת", "ואיבעית", "אימא", "בריחיא", "דידא"]
def paragraph9 : List String := ["מתני'", "דלא", "כר'", "חייא", "דתני", "ר'", "חייא", "אין", "אשה", "אלא", "ליופי", "אין", "אשה", "אלא", "לבנים", "ותני", "ר'", "חייא", "אין", "אשה", "אלא", "לתכשיטי", "אשה", "ותני", "ר'", "חייא", "הרוצה", "שיעדן", "את", "אשתו", "ילבישנה", "כלי", "פשתן", "הרוצה", "שילבין", "את", "בתו", "יאכילנה", "אפרוחים", "וישקנה", "חלב", "סמוך", "לפירקה:"]
def paragraph10 : List String := ["ומניקה", "את", "בנה:", "לימא", "מתניתין", "דלא", "כבית", "שמאי", "דתניא", "נדרה", "שלא", "להניק", "את", "בנה", "בש\"א", "שומטת", "דד", "מפיו", "בה\"א", "כופה", "ומניקתו", "נתגרשה", "אינו", "כופה", "ואם", "היה", "מכירה", "נותן", "לה", "שכרה", "וכופה", "ומניקתו", "מפני", "הסכנה"]
def paragraph11 : List String := ["אפי'", "תימא", "ב\"ש", "הכא", "במאי", "עסקינן", "כגון", "שנדרה", "היא", "וקיים", "לה", "הוא", "וקסברי", "ב\"ש", "הוא", "נותן", "אצבע", "בין", "שיניה", "וב\"ה", "סברי", "היא", "נתנה", "אצבע", "בין", "שיניה"]
def paragraph12 : List String := ["ונפלגו", "בכתובה", "בעלמא", "ועוד", "תניא", "בש\"א", "אינה", "מניקה", "אלא", "מחוורתא", "מתניתין", "דלא", "כב\"ש:"]
def paragraph13 : List String := ["אם", "היה", "מכירה:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def context59bp9 : List String := ["מתני'", "דלא", "כר'", "חייא", "דתני", "ר'", "חייא", "אין", "אשה", "אלא", "ליופי", "אין", "אשה", "אלא", "לבנים", "ותני", "ר'", "חייא", "אין", "אשה", "אלא", "לתכשיטי", "אשה", "ותני", "ר'", "חייא", "הרוצה", "שיעדן", "את", "אשתו", "ילבישנה", "כלי", "פשתן", "הרוצה", "שילבין", "את", "בתו", "יאכילנה", "אפרוחים", "וישקנה", "חלב", "סמוך", "לפירקה:"]
def context60ap1 : List String := ["עד", "כמה", "אמר", "רבא", "אמר", "רב", "ירמיה", "בר", "אבא", "אמר", "רב", "שלשה", "חדשים", "ושמואל", "אמר", "שלשים", "יום", "ורבי", "יצחק", "אמר", "ר'", "יוחנן", "חמשים", "יום", "אמר", "רב", "שימי", "בר", "אביי", "הלכה", "כרבי", "יצחק", "שאמר", "משום", "רבי", "יוחנן", "בשלמא", "רב", "ורבי", "יוחנן", "כל", "חד", "וחד", "כי", "חורפיה", "אלא", "לשמואל", "כי", "האי", "גוונא", "מי", "משכחת", "לה"]
def mill (hand : Bool) := (hand, !hand)
def duty (divorced recognized household : Bool) :=
  if divorced then (recognized, recognized) else (household, false)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((context59bp9.drop 5).take 2 = ["ר'", "חייא"]) else
  if p = «rava» then decide ((context60ap1.drop 2).take 2 = ["אמר", "רבא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((context60ap1.drop 5).take 4 = ["רב", "ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((context60ap1.drop 9).take 4 = ["אמר", "רב", "שלשה", "חדשים"]) else
  if p = «shmuel-(amora)» then decide ((context60ap1.drop 13).take 1 = ["ושמואל"]) else
  if p = «rabbi-yitzhak» then decide ((context60ap1.drop 17).take 2 = ["ורבי", "יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context60ap1.drop 20).take 2 = ["ר'", "יוחנן"]) else
  if p = «rav-shimi-b-abaye» then decide ((context60ap1.drop 25).take 4 = ["רב", "שימי", "בר", "אביי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 3).take 3 = ["אלא", "אימא", "מטחנת"] ∧
     (words.drop 8).take 2 = ["בריחיא", "דידא"] ∧
     (words.drop 17).take 4 = ["אין", "אשה", "אלא", "ליופי"]) ∧
    ((mill h).1 ≠ (mill h).2 ∧ (mill h).1 = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (r h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shimi-b-abaye» = true ∧
     (words.drop 62).take 5 = ["נדרה", "שלא", "להניק", "את", "בנה"] ∧
     (words.drop 80).take 3 = ["נותן", "לה", "שכרה"] ∧
     (words.drop 94).take 5 = ["שנדרה", "היא", "וקיים", "לה", "הוא"] ∧
     (words.drop 122).take 4 = ["מחוורתא", "מתניתין", "דלא", "כב\"ש:"] ∧
     (words.drop 126).take 3 = ["אם", "היה", "מכירה:"]) ∧
    (((context60ap1.drop 29).take 7 = ["הלכה", "כרבי", "יצחק", "שאמר", "משום", "רבי", "יוחנן"]) ∧ (duty true r h = (r, r) ∧ duty false r h = (h, false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

end Talmud.GrindingAndRecognition
