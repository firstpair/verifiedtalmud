import VerifiedTalmud.Catalog
/-! 87a:13. The ages cited by the skeptics put Abraham ten years ahead of Sarah. Keeping the passage’s ages as a starting point, Sarah reaches one hundred when Isaac is ten and Abraham is one hundred ten. -/
namespace Talmud.SarahAndAbrahamAtIsaacsBirth
open Catalog

def words : List String := ["מה", "עשה", "אברהם", "אבינו", "הלך", "וזימן", "כל", "גדולי", "הדור", "ושרה", "אמנו", "זימנה", "את", "נשותיהם", "וכל", "אחת", "ואחת", "הביאה", "בנה", "עמה", "ומניקתה", "לא", "הביאה", "ונעשה", "נס", "בשרה", "אמנו", "ונפתחו", "דדיה", "כשני", "מעיינות", "והניקה", "את", "כולן", "ועדיין", "היו", "מרננים", "ואומרים", "אם", "שרה", "הבת", "תשעים", "שנה", "תלד", "אברהם", "בן", "מאה", "שנה", "יוליד", "מיד", "נהפך", "קלסתר", "פנים", "של", "יצחק", "ונדמה", "לאברהם", "פתחו", "כולם", "ואמרו", "(בראשית", "כה,", "יט)", "אברהם", "הוליד", "את", "יצחק"]

def agesAtBirth (s a : Nat) := s = 90 ∧ a = 100

def inPassage (p : Person) : Bool :=
  if p = «sarah» then decide ((words.drop 39).take 1 = ["שרה"]) else
  if p = «abraham» then decide ((words.drop 2).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 54).take 1 = ["יצחק"]) else
  false

theorem textualCase (s a : Nat) :
    (inPassage «sarah» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 38).take 11 = ["אם", "שרה", "הבת", "תשעים", "שנה", "תלד", "אברהם", "בן", "מאה", "שנה", "יוליד"] ∧
     (words.drop 63).take 4 = ["אברהם", "הוליד", "את", "יצחק"]) ∧
    (agesAtBirth s a → a - s = 10) := by
  refine ⟨by decide, ?_⟩
  unfold agesAtBirth
  omega

theorem consequence (s a t : Nat) :
    (inPassage «sarah» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 38).take 11 = ["אם", "שרה", "הבת", "תשעים", "שנה", "תלד", "אברהם", "בן", "מאה", "שנה", "יוליד"]) ∧
    (agesAtBirth s a → s + t = 100 → t = 10 ∧ a + t = 110) := by
  refine ⟨by decide, ?_⟩
  unfold agesAtBirth
  omega

end Talmud.SarahAndAbrahamAtIsaacsBirth
