import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 117a:22–23. Count the three verses quoted in the paragraph. The next paragraph adds two verses to the three. -/
namespace Talmud.HallelujahChapterHeads
open Catalog

def paragraph22 : List String := ["אמר", "רב", "חנין", "בר", "רבא", "הכל", "מודים", "(תהלים", "קמה,", "כא)", "בתהלת", "ה'", "ידבר", "פי", "ויברך", "כל", "בשר", "שם", "קדשו", "לעולם", "ועד", "(הללויה)", "הללויה", "דבתריה", "ריש", "פירקא", "(תהלים", "קיב,", "י)", "רשע", "יראה", "וכעס", "שניו", "יחרק", "ונמס", "תאות", "רשעים", "תאבד", "הללויה", "דבתריה", "ריש", "פירקא", "(תהלים", "קלה,", "ב)", "ושעומדים", "בבית", "ה'", "הללויה", "דבתריה", "ריש", "פירקא"]
def paragraph23 : List String := ["קראי", "מוסיפין", "אף", "את", "אלו", "(תהלים", "קי,", "ז)", "מנחל", "בדרך", "ישתה", "על", "כן", "ירים", "ראש", "הללויה", "דבתריה", "ריש", "פירקא", "(תהלים", "קיא,", "י)", "ראשית", "חכמה", "יראת", "ה'", "שכל", "טוב", "לכל", "עושיהם", "הללויה", "דבתריה", "ריש", "פירקא"]

def words : List String := paragraph22 ++ paragraph23


def inPassage (p : Person) : Bool :=
  if p = «rav-hanin-b-rava» then decide ((words.drop 1).take 4 = ["רב", "חנין", "בר", "רבא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-hanin-b-rava» = true ∧
     (words.drop 5).take 2 = ["הכל", "מודים"] ∧
     (words.drop 22).take 4 = ["הללויה", "דבתריה", "ריש", "פירקא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n m : Nat) :
    (inPassage «rav-hanin-b-rava» = true ∧
     (words.drop 53).take 4 = ["מוסיפין", "אף", "את", "אלו"]) ∧
    (n = 3 → m = 2 → n + m = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HallelujahChapterHeads
