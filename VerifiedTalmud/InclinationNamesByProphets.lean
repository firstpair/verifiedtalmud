import VerifiedTalmud.Catalog
/-! 52a:8–9. Count one name for Solomon in this paragraph and three in the next, for Isaiah, Ezekiel and Joel. Count the names stumbling block, stone and hidden one. Joel has no catalog entry and is not linked. -/
namespace Talmud.InclinationNamesByProphets
open Catalog

def paragraph8 : List String := ["שלמה", "קראו", "שונא", "שנאמר", "(משלי", "כה,", "כא)", "אם", "רעב", "שנאך", "האכילהו", "לחם", "ואם", "צמא", "השקהו", "מים", "כי", "גחלים", "אתה", "חותה", "על", "ראשו", "וה'", "ישלם", "לך", "אל", "תקרי", "ישלם", "לך", "אלא", "ישלימנו", "לך"]
def paragraph9 : List String := ["ישעיה", "קראו", "מכשול", "שנאמר", "(ישעיהו", "נז,", "יד)", "סולו", "סולו", "פנו", "דרך", "הרימו", "מכשול", "מדרך", "עמי", "יחזקאל", "קראו", "אבן", "שנאמר", "(יחזקאל", "לו,", "כו)", "והסרתי", "את", "לב", "האבן", "מבשרכם", "ונתתי", "לכם", "לב", "בשר", "יואל", "קראו", "צפוני", "שנאמר", "(יואל", "ב,", "כ)", "ואת", "הצפוני", "ארחיק", "מעליכם", "ת\"ר", "ואת", "הצפוני", "ארחיק", "מעליכם", "זה", "יצה\"ר", "שצפון", "ועומד", "בלבו", "של", "אדם"]

def words : List String := paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 0).take 1 = ["שלמה"]) else
  if p = «isaiah» then decide ((words.drop 32).take 1 = ["ישעיה"]) else
  if p = «ezekiel» then decide ((words.drop 47).take 1 = ["יחזקאל"]) else
  false

theorem textualCase (s p : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 0).take 3 = ["שלמה", "קראו", "שונא"]) ∧
    (s = 1 → p = 3 → s + p = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 32).take 3 = ["ישעיה", "קראו", "מכשול"] ∧
     (words.drop 47).take 3 = ["יחזקאל", "קראו", "אבן"] ∧
     (words.drop 63).take 3 = ["יואל", "קראו", "צפוני"]) ∧
    (n = 3 → 2 < n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.InclinationNamesByProphets
