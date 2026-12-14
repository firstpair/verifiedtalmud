import VerifiedTalmud.Catalog
/-! 8b:12. Take the counts before, during and after the meal as reported in Ulla’s name or in the alternative teaching. Use the same three groups. The four later cups are matched in the text to four blessings. -/
namespace Talmud.MournersTenCups
open Catalog

def words : List String := ["אמר", "עולא", "ואמרי", "לה", "במתניתא", "תנא", "עשרה", "כוסות", "תקנו", "חכמים", "בבית", "האבל", "שלשה", "קודם", "אכילה", "כדי", "לפתוח", "את", "בני", "מעיו", "שלשה", "בתוך", "אכילה", "כדי", "לשרות", "אכילה", "שבמעיו", "וארבעה", "לאחר", "אכילה", "אחד", "כנגד", "הזן", "ואחד", "כנגד", "ברכת", "הארץ", "ואחד", "כנגד", "בונה", "ירושלים", "ואחד", "כנגד", "הטוב", "והמטיב"]

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 12).take 3 = ["שלשה", "קודם", "אכילה"] ∧
     (words.drop 20).take 3 = ["שלשה", "בתוך", "אכילה"] ∧
     (words.drop 27).take 3 = ["וארבעה", "לאחר", "אכילה"]) ∧
    (a = 3 → b = 3 → c = 4 → a + b + c = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 6).take 6 = ["עשרה", "כוסות", "תקנו", "חכמים", "בבית", "האבל"]) ∧
    (a + b + 4 = 10 → a = 3 → b = 3 ∧ a + b = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MournersTenCups
