import VerifiedTalmud.Catalog
/-! 23b:4–5. His three-cornered cut is the example of a piece identifiable by its shape. The flag marks jars that have been sealed and marked. Rav Hoshaya adds a further case. -/
namespace Talmud.SignInTheCutAndMarkedJars
open Catalog

def paragraph4 : List String := ["הכא", "במאי", "עסקינן", "בדאיכא", "סימנא", "בפסקא", "כי", "הא", "דרבה", "בר", "רב", "הונא", "מחתיך", "ליה", "אתלתא", "קרנתא", "דיקא", "נמי", "דקתני", "דומיא", "דדג", "נשוך", "שמע", "מינה"]
def paragraph5 : List String := ["אמר", "מר", "חביות", "של", "יין", "ושל", "שמן", "ושל", "תבואה", "ושל", "גרוגרות", "ושל", "זיתים", "הרי", "אלו", "שלו", "והא", "תנן", "כדי", "יין", "וכדי", "שמן", "חייב", "להכריז", "א\"ר", "זירא", "אמר", "רב", "מתניתין", "ברשום", "מכלל", "דברייתא", "בפתוח", "אי", "בפתוח", "אבידה", "מדעת", "היא", "אמר", "רב", "הושעיא", "במציף"]

def words : List String := paragraph4 ++ paragraph5
abbrev mustAnnounce (marked : Bool) := marked

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 8).take 4 = ["דרבה", "בר", "רב", "הונא"]) else
  if p = «rav-zera» then decide ((words.drop 49).take 1 = ["זירא"]) else
  if p = «rav» then decide ((words.drop 50).take 2 = ["אמר", "רב"]) else
  if p = «rav-hoshaya» then decide ((words.drop 64).take 1 = ["הושעיא"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 12).take 4 = ["מחתיך", "ליה", "אתלתא", "קרנתא"]) ∧
    (k = 3 → k - 1 = 2 ∧ k = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 52).take 2 = ["מתניתין", "ברשום"]) ∧
    (mustAnnounce m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SignInTheCutAndMarkedJars
