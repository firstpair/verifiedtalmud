import VerifiedTalmud.Catalog
/-! 18b:9–12. Two years counted from date to date can hold three harvests. Count the year of the walled city, the years of the field, the six of the servant, and those of the son and of the daughter. Rav Giddel in the name of Rav and Rav Yosef then explain the last two differently. -/
namespace Talmud.YearsCountedToTheHour
open Catalog

def paragraph9 : List String := ["שנה", "האמורה", "בבתי", "ערי", "חומה", "דכתיב", "(ויקרא", "כה,", "כט)", "עד", "תום", "שנת", "ממכרו", "ממכרו", "שלו", "ולא", "שנה", "למנין", "עולם"]
def paragraph10 : List String := ["שתי", "שנים", "שבשדה", "אחוזה", "דכתיב", "(ויקרא", "כה,", "טו)", "במספר", "שני", "תבואות", "ימכר", "לך", "פעמים", "שאדם", "אוכל", "שלש", "תבואות", "בשתי", "שנים"]
def paragraph11 : List String := ["שש", "שבעבד", "עברי", "דכתיב", "(שמות", "כא,", "ב)", "שש", "שנים", "יעבוד", "ובשביעית", "זימנין", "דבשביעית", "נמי", "יעבוד"]
def paragraph12 : List String := ["ושבבן", "ושבבת", "כולן", "מעת", "לעת", "למאי", "הילכתא", "אמר", "רב", "גידל", "אמר", "רב", "לערכין", "רב", "יוסף", "אמר", "לפרקין", "דיוצא", "דופן"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 61).take 3 = ["אמר", "רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 64).take 3 = ["אמר", "רב", "לערכין"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 67).take 3 = ["רב", "יוסף", "אמר"]) else
  false

theorem textualCase (y c : Nat) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 32).take 7 = ["פעמים", "שאדם", "אוכל", "שלש", "תבואות", "בשתי", "שנים"]) ∧
    (y = 2 → c = 3 → y < c) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c d e : Nat) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 54).take 5 = ["ושבבן", "ושבבת", "כולן", "מעת", "לעת"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YearsCountedToTheHour
