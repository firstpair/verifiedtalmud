import VerifiedTalmud.Catalog
/-! 155b:8–9. Rava reverses the initial decision once the seller demonstrates understanding. Comparing an independent-origin test with a comprehension test, the outcome changes only for a coached answer that the seller actually understands. The relatives’ claim about coaching is compatible with both outcomes under Rava’s explanation. With coaching fixed, opposite decisions require distinct findings on comprehension. -/
namespace Talmud.RavaAndTheYoungSellersReply
open Catalog

def paragraph8 : List String := ["(והא", "דרבא", "לאו", "בפירוש", "איתמר", "אלא", "מכללא", "איתמר", "ד)", "ההוא", "פחות", "מבן", "עשרים", "דאזל", "זבין", "נכסי", "[אבוהו", "כגידל", "בר", "מנשיא]", "אתא", "לקמיה", "דרבא", "אמרו", "ליה", "קרוביה", "זיל", "אכול", "תמרי", "ושדי", "ביה", "קשייתא", "בי", "רבא", "עבד", "הכי", "אמר", "להו", "זביניה", "לאו", "זביני"]
def paragraph9 : List String := ["כי", "קא", "כתבו", "ליה", "שטרא", "אמרו", "ליה", "לקוחות", "זיל", "אימא", "ליה", "לרבא", "מגלת", "אסתר", "בזוזא", "שטרא", "דמר", "בזוזא", "אזל", "א\"ל", "אמר", "להו", "זביניה", "זביני", "אמרו", "ליה", "קרוביה", "לקוחות", "אגמרוהו", "אמר", "להו", "מסברי", "ליה", "סבר", "כיון", "דמסברי", "ליה", "וסבר", "מידע", "ידע", "והאי", "דעבד", "הכי", "חוצפא", "יתירא", "הוא", "דהוה", "ביה"]

def words : List String := paragraph8 ++ paragraph9
def byOrigin (coached understands : Bool) := !coached && understands
def byUnderstanding (_coached understands : Bool) := understands

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["דרבא"]) else
  false

theorem textualCase (c u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 36).take 5 = ["אמר", "להו", "זביניה", "לאו", "זביני"] ∧
     (words.drop 61).take 4 = ["אמר", "להו", "זביניה", "זביני"] ∧
     (words.drop 72).take 3 = ["מסברי", "ליה", "סבר"]) ∧
    (byOrigin c u ≠ byUnderstanding c u ↔ c = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases u <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 68).take 2 = ["לקוחות", "אגמרוהו"] ∧
     (words.drop 75).take 6 = ["כיון", "דמסברי", "ליה", "וסבר", "מידע", "ידע"]) ∧
    (byUnderstanding true a ≠ byUnderstanding true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavaAndTheYoungSellersReply
