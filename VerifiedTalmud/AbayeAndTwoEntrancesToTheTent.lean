import VerifiedTalmud.Catalog
/-! 44b:5–7. Treat immersion as a prerequisite in both cases. Requiring sunset as well changes the answer precisely for one who has immersed but has yet to reach sunset. This isolates the case under discussion in Abaye’s challenge. The two quotations contain the same four-word phrase for the entrance. One places it before the words for the priest, the other after them. The comparison tests sequence and leaves the legal analogy open. -/
namespace Talmud.AbayeAndTwoEntrancesToTheTent
open Catalog

def paragraph5 : List String := ["אמר", "אביי", "אשכחתינהו", "לחבריה", "דרב", "נתן", "בר", "הושעיא", "דיתבין", "וקאמרין", "(ויקרא", "טו,", "יד)", "ובא", "לפני", "ה'", "אל", "פתח", "אהל", "מועד", "ונתנם", "אל", "הכהן", "אימתי", "הוא", "[בא]", "בזמן", "שהוא", "טבל", "ועשה", "הערב", "שמש", "אין", "לא", "טבל", "ועשה", "הערב", "שמש", "לא"]
def paragraph6 : List String := ["אלמא", "קסבר", "טבול", "יום", "של", "זב", "כזב", "דמי"]
def paragraph7 : List String := ["אמינא", "להון", "אנא", "אלא", "מעתה", "גבי", "נזיר", "טמא", "נמי", "דכתיב", "((במדבר", "ו,", "י)", "והביא", "אותם)", "אל", "הכהן", "אל", "פתח", "אהל", "מועד", "אימתי", "הוא", "[בא]", "בזמן", "שטבל", "ועשה", "הערב", "שמש"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def ready (immersed sunset : Bool) := immersed && sunset

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 26).take 6 = ["בזמן", "שהוא", "טבל", "ועשה", "הערב", "שמש"] ∧
     (words.drop 52).take 4 = ["גבי", "נזיר", "טמא", "נמי"] ∧
     (words.drop 71).take 5 = ["בזמן", "שטבל", "ועשה", "הערב", "שמש"]) ∧
    (ready i s ≠ i ↔ i = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 7 = ["אל", "פתח", "אהל", "מועד", "ונתנם", "אל", "הכהן"] ∧
     (words.drop 62).take 6 = ["אל", "הכהן", "אל", "פתח", "אהל", "מועד"]) ∧
    ((words.drop 16).take 4 = (words.drop 64).take 4 ∧ (words.drop 21).take 2 = (words.drop 62).take 2 ∧ 16 < 21 ∧ 62 < 64) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeAndTwoEntrancesToTheTent
