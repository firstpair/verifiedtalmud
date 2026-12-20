import VerifiedTalmud.Catalog
/-! 19a:9, 19a:10. Compare the materials named for walls with those named for insulation. Residue and dung appear in both. Rav Yosef’s explanation of the missing stones concerns ordinary practice. Test mentions rather than inferred rulings. Abaye suggests mutual supplementation and Rava later offers separate physical explanations. -/
namespace Talmud.SandAndStonesInTwoLists
open Catalog

def paragraph9 : List String := ["מרחיקין", "את", "הגפת", "ואת", "הזבל", "ואת", "המלח", "ואת", "הסלעים", "וכו':", "תנן", "התם", "במה", "טומנין", "ובמה", "אין", "טומנין"]
def paragraph10 : List String := ["אין", "טומנין", "לא", "בגפת", "ולא", "בזבל", "ולא", "במלח", "ולא", "בסיד", "ולא", "בחול", "בין", "לחין", "בין", "יבשין", "מאי", "שנא", "הכא", "דקתני", "סלעים", "ולא", "קתני", "חול", "ומאי", "שנא", "התם", "דקתני", "חול", "ולא", "קתני", "סלעים"]
def context19ap11 : List String := ["אמר", "רב", "יוסף", "לפי", "שאין", "דרכן", "של", "בני", "אדם", "להטמין", "בסלעים", "אמר", "ליה", "אביי", "וכי", "דרכן", "של", "בני", "אדם", "להטמין", "בגיזי", "צמר", "ולשונות", "של", "ארגמן", "דתניא", "טומנין", "בגיזי", "צמר", "ובציפי", "צמר", "ובלשונות", "של", "ארגמן", "ובמוכין", "ואין", "מטלטלין", "אותן"]
def context19ap12 : List String := ["אלא", "אמר", "אביי", "(איוב", "לו,", "לג)", "יגיד", "עליו", "ריעו", "תנא", "הכא", "סלעים", "וה\"ה", "לחול", "תנא", "התם", "חול", "והוא", "הדין", "לסלעים", "א\"ל", "רבא", "אי", "יגיד", "עליו", "ריעו", "ליתנינהו", "לכולהו", "בחדא", "וליתני", "חדא", "מנייהו", "באידך", "וה\"ה", "לאידך"]
def context19ap13 : List String := ["אלא", "אמר", "רבא", "התם", "היינו", "טעמא", "דלא", "קתני", "סלעים", "משום", "דמשתכי", "לה", "לקדרה", "הכא", "היינו", "טעמא", "דלא", "קתני", "חול", "משום", "דמחמימי", "חיים", "ומקרירי", "קריר"]
def words : List String := paragraph9 ++ paragraph10

inductive Material where | residue | dung | salt | lime | sand | stone
  deriving DecidableEq
def mentioned (wall : Bool) (m : Material) := if wall then m != .sand else m != .stone

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context19ap11.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((context19ap12.drop 1).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context19ap13.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem common (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 5 = ["מרחיקין", "את", "הגפת", "ואת", "הזבל"] ∧
     (words.drop 12).take 5 = ["במה", "טומנין", "ובמה", "אין", "טומנין"]) ∧
    (mentioned w .residue = true ∧ mentioned w .dung = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem difference (m : Material) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 4 = ["בין", "לחין", "בין", "יבשין"] ∧
     (words.drop 35).take 6 = ["הכא", "דקתני", "סלעים", "ולא", "קתני", "חול"] ∧
     (words.drop 43).take 6 = ["התם", "דקתני", "חול", "ולא", "קתני", "סלעים"]) ∧
    (mentioned true m ≠ mentioned false m ↔ m = .sand ∨ m = .stone) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SandAndStonesInTwoLists
