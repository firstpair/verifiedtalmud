import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:11. The Mishnah’s list for the seventeenth of Tammuz on 26b puts the cessation of the daily offering second. Verify its position and the separate marker of received tradition here. Compare the notice concerning Apostomos and the question seeking a verse for the image in the Sanctuary. The shared terminal marker distinguishes the two traditional reports from the following exposition. -/
namespace Talmud.TheDailyOfferingInTheTammuzList
open Catalog

def words : List String := ["בטל", "התמיד", "גמרא:"]

def context28bp14 : List String := ["שרף", "אפוסטמוס", "את", "התורה", "גמרא:"]
def context28bp8 : List String := ["ה'", "דברים", "אירעו", "את", "אבותינו", "בשבעה", "עשר", "בתמוז", "כו':", "נשתברו", "הלוחות", "מנלן", "דתניא", "בששה", "לחדש", "ניתנו", "עשרת", "הדברות", "לישראל", "רבי", "יוסי", "אומר", "בשבעה", "בו", "מאן", "דאמר", "בששה", "ניתנו", "בששה", "ניתנו", "ובשבעה", "עלה", "משה"]
def context26bp1 : List String := ["נשתברו", "הלוחות", "ובטל", "התמיד", "והובקעה", "העיר", "ושרף", "אפוסטמוס", "את", "התורה", "והעמיד", "צלם", "בהיכל"]
def context28bp15 : List String := ["העמיד", "צלם", "בהיכל", "מנלן", "דכתיב", "(דניאל", "יב,", "יא)", "ומעת", "הוסר", "התמיד", "ולתת", "שקוץ", "שומם"]
def tradition (line : List String) := line.getLast? == some "גמרא:"
def inPassage (p : Person) : Bool :=
  if p = «apostomos» then decide ((context28bp14.drop 1).take 1 = ["אפוסטמוס"]) else
  false

theorem textualCase  :
    ((words.drop 0).take 3 = ["בטל", "התמיד", "גמרא:"]) ∧
    (((context28bp8.drop 0).take 8 = ["ה'", "דברים", "אירעו", "את", "אבותינו", "בשבעה", "עשר", "בתמוז"] ∧ (context26bp1.drop 0).take 6 = ["נשתברו", "הלוחות", "ובטל", "התמיד", "והובקעה", "העיר"]) ∧ ((context26bp1.drop 2).take 2 = ["ובטל","התמיד"] ∧ tradition words = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «apostomos» = true ∧
     (words.drop 0).take 3 = ["בטל", "התמיד", "גמרא:"]) ∧
    (((context28bp14.drop 0).take 5 = ["שרף", "אפוסטמוס", "את", "התורה", "גמרא:"] ∧ (context28bp15.drop 0).take 5 = ["העמיד", "צלם", "בהיכל", "מנלן", "דכתיב"]) ∧ (tradition words = tradition context28bp14 ∧ tradition words ≠ tradition context28bp15)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDailyOfferingInTheTammuzList
