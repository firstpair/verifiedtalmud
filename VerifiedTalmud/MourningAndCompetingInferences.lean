import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.SeatedScholarAndSeatedService
/-! 16b:5, 16b:12, 16b:18. For this inference separate a warning used to establish invalidation from a text already specifying profanation. Use the account of the burned offering only under the interpretation named in the answer. Reuse the posture tests in Rav Mesharshiyya’s earlier non-priest argument. A seated scholar remains the instance for which testimony and Temple service diverge. Tabulate the premises in the objections to Rava. Pair the High Priest with the individual rite and an ordinary priest with the communal rite. Rava bar Ahilai tests reversing the analogy. Each row reverses the other on exchanging the impediment. -/
namespace Talmud.MourningAndCompetingInferences
open Catalog

def paragraph5 : List String := ["היכן", "מוזהר", "אילימא", "מומן", "המקדש", "לא", "יצא", "חילול", "בגופיה", "כתיב", "ביה", "אלא", "(ויקרא", "י,", "יט)", "מהן", "הקריבו", "וקסבר", "מפני", "אנינות", "נשרפה"]
def paragraph12 : List String := ["מה", "לשם", "יושב", "שכן", "פסול", "לעדות", "שם", "יושב", "לא", "פריך", "ואם", "תימצי", "לומר", "פריך", "אתיא", "מיושב", "ומחדא", "מהנך:"]
def paragraph18 : List String := ["(ולא", "תותר", "ולא", "תותר", "אנינות", "וטומאה", "טומאה", "יחיד", "ויחיד", "ציבור", "סימן)"]
def context16bp10 : List String := ["רב", "משרשיא", "אמר", "אתיא", "בקל", "וחומר", "מיושב", "ומה", "יושב", "שאוכל", "אם", "עבד", "חילל", "אונן", "שאינו", "אוכל", "אינו", "דין", "שאם", "עבד", "חילל"]
def context16bp13 : List String := ["אונן", "פסול:", "אמר", "רבא", "לא", "שנו", "אלא", "בקרבן", "יחיד", "אבל", "בקרבן", "צבור", "מרצה", "קל", "וחומר", "מטומאה"]
def context16bp15 : List String := ["מתקיף", "לה", "רבא", "בר", "אהילאי", "לא", "תותר", "אנינות", "אצל", "כהן", "גדול", "בקרבן", "יחיד", "מקל", "וחומר", "ומה", "טומאה", "שהותרה", "אצל", "כהן", "הדיוט", "בצבור", "לא", "הותרה", "אצל", "כהן", "גדול", "בקרבן", "יחיד", "אנינות", "שלא", "הותרה", "אצל", "כהן", "הדיוט", "בקרבן", "צבור", "אינו", "דין", "שלא", "תותר", "אצל", "כהן", "גדול", "בקרבן", "יחיד"]
def context16bp4 : List String := ["בעל", "מום", "יוכיח", "וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שהן", "מוזהרין", "ואם", "עבדו", "חיללו", "אף", "אני", "אביא", "אונן", "שמוזהר", "ואם", "עבד", "חילל"]
def context16bp11 : List String := ["מה", "ליושב", "שכן", "פסול", "לעדות", "מיושב", "תלמיד", "חכם"]
def context16bp14 : List String := ["מה", "טומאה", "שלא", "הותרה", "מכללה", "אצל", "כהן", "גדול", "בקרבן", "יחיד", "הותרה", "אצל", "הדיוט", "בקרבן", "צבור", "אנינות", "שהותרה", "מכללה", "אצל", "כהן", "גדול", "בקרבן", "יחיד", "אינו", "דין", "שהותרה", "אצל", "כהן", "הדיוט", "בקרבן", "ציבור"]
def context16bp16 : List String := ["ותותר", "טומאה", "אצל", "כ\"ג", "בקרבן", "יחיד", "מק\"ו", "ומה", "אנינות", "שלא", "הותר", "אצל", "כהן", "הדיוט", "בקרבן", "צבור", "הותרה", "אצל", "כהן", "גדול", "בקרבן", "יחיד", "טומאה", "שהותרה", "אצל", "כהן", "הדיוט", "בקרבן", "צבור", "אינו", "דין", "שהותרה", "אצל", "כ\"ג", "בקרבן", "יחיד"]
def context16bp17 : List String := ["ולא", "תותר", "טומאה", "אצל", "כהן", "הדיוט", "בקרבן", "צבור", "מקל", "וחומר", "ומה", "אנינות", "שהותרה", "אצל", "כ\"ג", "בקרבן", "יחיד", "לא", "הותרה", "אצל", "כהן", "הדיוט", "בקרבן", "צבור", "טומאה", "שלא", "הותרה", "אצל", "כהן", "גדול", "בקרבן", "יחיד", "אינו", "דין", "שלא", "תותר", "בכהן", "הדיוט", "בקרבן", "צבור"]
def words : List String := paragraph5 ++ paragraph12 ++ paragraph18

open SeatedScholarAndSeatedService
def premise (warning explicitDefect : Bool) := warning && !explicitDefect
def comparison (mourning highPrivate : Bool) := decide (mourning = highPrivate)

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((context16bp10.drop 0).take 2 = ["רב", "משרשיא"]) else
  if p = «rava» then decide ((context16bp13.drop 2).take 2 = ["אמר", "רבא"]) else
  if p = «rava-b-ahilai» then decide ((context16bp15.drop 2).take 3 = ["רבא", "בר", "אהילאי"]) else
  false

theorem independentPremise (w d : Bool) :
    ((context16bp4.drop 23).take 5 = ["אף", "אני", "אביא", "אונן", "שמוזהר"] ∧
     (words.drop 7).take 4 = ["חילול", "בגופיה", "כתיב", "ביה"] ∧
     (words.drop 18).take 3 = ["מפני", "אנינות", "נשרפה"]) ∧
    (premise w d ≠ w ↔ w = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem samePostureObjection (h : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (context16bp11.drop 5).take 3 = ["מיושב", "תלמיד", "חכם"] ∧
     (words.drop 21).take 6 = ["מה", "לשם", "יושב", "שכן", "פסול", "לעדות"] ∧
     (words.drop 27).take 4 = ["שם", "יושב", "לא", "פריך"]) ∧
    ((testimony true h = true ∧ service true true = false) ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem opposedComparisons (m c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rava-b-ahilai» = true ∧
     (context16bp14.drop 15).take 3 = ["אנינות", "שהותרה", "מכללה"] ∧
     (context16bp16.drop 0).take 2 = ["ותותר", "טומאה"] ∧
     (context16bp17.drop 0).take 3 = ["ולא", "תותר", "טומאה"] ∧
     (words.drop 43).take 6 = ["אנינות", "וטומאה", "טומאה", "יחיד", "ויחיד", "ציבור"]) ∧
    (comparison m true ≠ comparison m false ∧ comparison m c = comparison (!m) (!c)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.MourningAndCompetingInferences
