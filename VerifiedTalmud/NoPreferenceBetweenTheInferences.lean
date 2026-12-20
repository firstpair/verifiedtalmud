import VerifiedTalmud.Catalog
import VerifiedTalmud.MourningAndCompetingInferences
/-! 17a:1, 17a:4–5, 17a:10. Use the opposing inferences of Rava bar Ahilai. Copying either setting across to the other changes the existing comparison in both rows. This test does not privilege a direction. In the reply to the challenge to Rabbi Simai, the analogy turns on disqualification from teruma. A prohibited act alone does not supply that condition. The objection proposes learning from cases still missing an act. Rabba’s reply treats the zav still awaiting atonement as retaining the stronger status. Under that distinction the proposed transfer fails. -/
namespace Talmud.NoPreferenceBetweenTheInferences
open Catalog

def paragraph1 : List String := ["אלא", "איכא", "למיפרך", "הכי", "ואיכא", "למיפרך", "הכי", "כל", "חדא", "וחדא", "תיקו", "בדוכתיה:"]
def paragraph4 : List String := ["אימא", "תנהו", "ענין", "לקורח", "קרחה", "ולמשחית", "פאת", "זקן"]
def paragraph5 : List String := ["טבול", "יום", "דאם", "עבד", "במיתה", "מנא", "לן", "דגמר", "חילול", "חילול", "מתרומה", "דפסיל", "בתרומה", "מחיל", "עבודה", "דלא", "פסיל", "בתרומה", "לא", "מחיל", "עבודה"]
def paragraph10 : List String := ["אלא", "לא", "לכתוב", "רחמנא", "בטבול", "יום", "ותיתי", "מהנך", "דמאי", "פרכת", "מה", "להנך", "שכן", "מחוסרים", "מעשה", "סוף", "סוף", "קלישא", "לה", "טומאתן"]
def context16bp15 : List String := ["מתקיף", "לה", "רבא", "בר", "אהילאי", "לא", "תותר", "אנינות", "אצל", "כהן", "גדול", "בקרבן", "יחיד", "מקל", "וחומר", "ומה", "טומאה", "שהותרה", "אצל", "כהן", "הדיוט", "בצבור", "לא", "הותרה", "אצל", "כהן", "גדול", "בקרבן", "יחיד", "אנינות", "שלא", "הותרה", "אצל", "כהן", "הדיוט", "בקרבן", "צבור", "אינו", "דין", "שלא", "תותר", "אצל", "כהן", "גדול", "בקרבן", "יחיד"]
def context17ap2 : List String := ["טבול", "יום:", "מנלן", "דתניא", "רבי", "סימאי", "אומר", "רמז", "לטבול", "יום", "שאם", "עבד", "חילל", "מנין", "ת\"ל", "(ויקרא", "כא,", "ו)", "קדושים", "יהיו", "ולא", "יחללו"]
def context17ap6 : List String := ["אמר", "רבה", "למה", "לי", "דכתב", "רחמנא", "טמא", "וטבול", "יום", "ומחוסר", "כפורים"]
def context16bp16 : List String := ["ותותר", "טומאה", "אצל", "כ\"ג", "בקרבן", "יחיד", "מק\"ו", "ומה", "אנינות", "שלא", "הותר", "אצל", "כהן", "הדיוט", "בקרבן", "צבור", "הותרה", "אצל", "כהן", "גדול", "בקרבן", "יחיד", "טומאה", "שהותרה", "אצל", "כהן", "הדיוט", "בקרבן", "צבור", "אינו", "דין", "שהותרה", "אצל", "כ\"ג", "בקרבן", "יחיד"]
def context16bp17 : List String := ["ולא", "תותר", "טומאה", "אצל", "כהן", "הדיוט", "בקרבן", "צבור", "מקל", "וחומר", "ומה", "אנינות", "שהותרה", "אצל", "כ\"ג", "בקרבן", "יחיד", "לא", "הותרה", "אצל", "כהן", "הדיוט", "בקרבן", "צבור", "טומאה", "שלא", "הותרה", "אצל", "כהן", "גדול", "בקרבן", "יחיד", "אינו", "דין", "שלא", "תותר", "בכהן", "הדיוט", "בקרבן", "צבור"]
def context16bp18 : List String := ["(ולא", "תותר", "ולא", "תותר", "אנינות", "וטומאה", "טומאה", "יחיד", "ויחיד", "ציבור", "סימן)"]
def context17bp1 : List String := ["קסבר", "מחוסר", "כפורים", "דזב", "כזב", "דמי"]
def words : List String := paragraph1 ++ paragraph4 ++ paragraph5 ++ paragraph10

open MourningAndCompetingInferences
def extendTo (sourceApplies distinct : Bool) := sourceApplies && !distinct

def inPassage (p : Person) : Bool :=
  if p = «rebbi-simai» then decide ((context17ap2.drop 4).take 2 = ["רבי", "סימאי"]) else
  if p = «rabbah-b-nachmani» then decide ((context17ap6.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem leaveInPlace (m c : Bool) :
    ((context16bp15.drop 2).take 3 = ["רבא", "בר", "אהילאי"] ∧
     (context16bp16.drop 0).take 2 = ["ותותר", "טומאה"] ∧
     (context16bp17.drop 0).take 3 = ["ולא", "תותר", "טומאה"] ∧
     (context16bp18.drop 9).take 2 = ["ציבור", "סימן)"] ∧
     (words.drop 1).take 6 = ["איכא", "למיפרך", "הכי", "ואיכא", "למיפרך", "הכי"] ∧
     (words.drop 7).take 5 = ["כל", "חדא", "וחדא", "תיקו", "בדוכתיה:"]) ∧
    (comparison m c ≠ comparison m (!c) ∧ comparison m c ≠ comparison (!m) c) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem profanationFromTeruma (forbidden blocked : Bool) :
    (inPassage «rebbi-simai» = true ∧
     (words.drop 15).take 5 = ["לקורח", "קרחה", "ולמשחית", "פאת", "זקן"] ∧
     (words.drop 31).take 4 = ["דפסיל", "בתרומה", "מחיל", "עבודה"]) ∧
    ((forbidden && blocked) ≠ forbidden ↔ forbidden = true ∧ blocked = false) := by
  refine ⟨by decide, ?_⟩
  cases forbidden <;> cases blocked <;> decide

theorem missingAtonement (h : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context17bp1.drop 1).take 5 = ["מחוסר", "כפורים", "דזב", "כזב", "דמי"] ∧
     (words.drop 53).take 3 = ["שכן", "מחוסרים", "מעשה"] ∧
     (words.drop 58).take 3 = ["קלישא", "לה", "טומאתן"]) ∧
    (extendTo h true ≠ extendTo h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NoPreferenceBetweenTheInferences
