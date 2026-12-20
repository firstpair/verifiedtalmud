import VerifiedTalmud.Catalog
/-! 6a:1, 6a:2. The opening schedule fits Rav Mattana and prompts the question for bar Padda. Count the interval between shaving days, leaving inclusion of a partial day for the reply. The answer invokes the closing schedule after shaving on day thirty and distinguishes a stipulation for complete days in the opening. The next response about a shared day is compatible with the same difference in dates. -/
namespace Talmud.TheTwoShavingDates
open Catalog

def paragraph1 : List String := ["אלא", "לבר", "פדא", "קשיא"]
def paragraph2 : List String := ["אמר", "לך", "בר", "פדא", "אימא", "סיפא", "ואם", "גילח", "את", "הראשונה", "ליום", "שלשים", "מגלח", "את", "השניה", "ליום", "ששים", "אלא", "סיפא", "מסייעא", "ליה", "רישא", "באומר", "שלימים"]
def context5bp8 : List String := ["תנן", "מי", "שנזר", "ב'", "נזירות", "מגלח", "את", "הראשונה", "יום", "ל'", "ואחד", "והשניה", "ליום", "ששים", "ואחד", "בשלמא", "לרב", "מתנא", "ניחא"]
def context6ap3 : List String := ["ולרב", "מתנא", "קשיא", "סיפא", "אמר", "לך", "רב", "מתנא", "כדקתני", "סיפא", "יום", "שלשים", "עולה", "לכאן", "ולכאן"]
def words : List String := paragraph1 ++ paragraph2

def nextDate (first : Nat) := first + 30

def inPassage (p : Person) : Bool :=
  if p = «bar-padda» then decide ((words.drop 1).take 2 = ["לבר", "פדא"]) else
  if p = «rav-matenah» then decide ((context5bp8.drop 15).take 3 = ["בשלמא", "לרב", "מתנא"]) else
  false

theorem opening (first : Nat) :
    (inPassage «bar-padda» = true ∧
     inPassage «rav-matenah» = true ∧
     (context5bp8.drop 8).take 7 = ["יום", "ל'", "ואחד", "והשניה", "ליום", "ששים", "ואחד"] ∧
     (words.drop 0).take 4 = ["אלא", "לבר", "פדא", "קשיא"]) ∧
    (nextDate first = 61 ↔ first = 31) := by
  refine ⟨by decide, ?_⟩
  unfold nextDate
  omega

theorem closing (d : Nat) :
    (inPassage «bar-padda» = true ∧
     (context6ap3.drop 10).take 5 = ["יום", "שלשים", "עולה", "לכאן", "ולכאן"] ∧
     (words.drop 10).take 11 = ["ואם", "גילח", "את", "הראשונה", "ליום", "שלשים", "מגלח", "את", "השניה", "ליום", "ששים"]) ∧
    (nextDate 30 = 60 ∧ nextDate 31 = 61 ∧ nextDate (d+1) - nextDate d = 1) := by
  refine ⟨by decide, ?_⟩
  unfold nextDate
  omega

end Talmud.TheTwoShavingDates
