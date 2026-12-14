import VerifiedTalmud.Catalog
/-! 19a:11–12. Wool fleece, combed wool, strips of purple wool and soft rags. Abaye cites them against Rav Yosef’s appeal to what people usually use. On “its neighbour tells of it” an item taught in either place applies in both. Rava objects that then all could be taught in one place. -/
namespace Talmud.RocksSandAndInsulation
open Catalog

def paragraph11 : List String := ["אמר", "רב", "יוסף", "לפי", "שאין", "דרכן", "של", "בני", "אדם", "להטמין", "בסלעים", "אמר", "ליה", "אביי", "וכי", "דרכן", "של", "בני", "אדם", "להטמין", "בגיזי", "צמר", "ולשונות", "של", "ארגמן", "דתניא", "טומנין", "בגיזי", "צמר", "ובציפי", "צמר", "ובלשונות", "של", "ארגמן", "ובמוכין", "ואין", "מטלטלין", "אותן"]
def paragraph12 : List String := ["אלא", "אמר", "אביי", "(איוב", "לו,", "לג)", "יגיד", "עליו", "ריעו", "תנא", "הכא", "סלעים", "וה\"ה", "לחול", "תנא", "התם", "חול", "והוא", "הדין", "לסלעים", "א\"ל", "רבא", "אי", "יגיד", "עליו", "ריעו", "ליתנינהו", "לכולהו", "בחדא", "וליתני", "חדא", "מנייהו", "באידך", "וה\"ה", "לאידך"]

def words : List String := paragraph11 ++ paragraph12
abbrev applies (taughtHere taughtThere : Bool) := taughtHere || taughtThere

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 11).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «rava» then decide ((words.drop 59).take 3 = ["רבא", "אי", "יגיד"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 9 = ["טומנין", "בגיזי", "צמר", "ובציפי", "צמר", "ובלשונות", "של", "ארגמן", "ובמוכין"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 47).take 11 = ["תנא", "הכא", "סלעים", "וה\"ה", "לחול", "תנא", "התם", "חול", "והוא", "הדין", "לסלעים"]) ∧
    (applies h t = false ↔ h = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

end Talmud.RocksSandAndInsulation
