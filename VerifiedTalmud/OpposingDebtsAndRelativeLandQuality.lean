import VerifiedTalmud.Catalog
/-! 110a:6–12. With the poorer owner collecting first, the incoming medium field is his best under personal appraisal. Under general appraisal he returns that field. Compare the initial proposed sequence with the final mixed holding. Encode the two collection orders described in the discussion for personal appraisal. -/
namespace Talmud.OpposingDebtsAndRelativeLandQuality
open Catalog

def paragraph6 : List String := ["דכולי", "עלמא", "עידית", "ועידית", "בינונית", "ובינונית", "זיבורית", "וזיבורית", "ודאי", "הפוכי", "מטרתא", "הוא"]
def paragraph7 : List String := ["כי", "פליגי", "דאית", "ליה", "לחד", "בינונית", "ולחד", "זיבורית", "רב", "נחמן", "סבר", "זה", "גובה", "וזה", "גובה", "קסבר", "בשלו", "הן", "שמין"]
def paragraph8 : List String := ["אתי", "בעל", "זיבורית", "וגבי", "ליה", "לבינונית", "דהוה", "גביה", "עידית", "ואתא", "ההוא", "ושקיל", "זיבורית"]
def paragraph9 : List String := ["ורב", "ששת", "אמר", "הפוכי", "מטרתא", "למה", "לי", "קסבר", "בשל", "כל", "אדם", "הן", "שמין", "סוף", "סוף", "כי", "אתי", "ההוא", "בינונית", "דנפשיה", "קשקיל"]
def paragraph10 : List String := ["ולרב", "נחמן", "מאי", "חזית", "דאתי", "בעל", "זיבורית", "ברישא", "ליתי", "בעל", "בינונית", "ברישא", "וליגבי", "זיבורית", "וליהדר", "וליגבי", "ניהליה"]
def paragraph11 : List String := ["לא", "צריכא", "דקדים", "תבעיה", "סוף", "סוף", "כי", "אתו", "למגבי", "בהדי", "הדדי", "קאתו"]
def paragraph12 : List String := ["אלא", "לא", "צריכא", "דאית", "ליה", "לחד", "עידית", "ובינונית", "ואית", "ליה", "לחד", "זיבורית", "מר", "סבר", "בשלו", "הן", "שמין", "ומר", "סבר", "בשל", "כל", "אדם", "הן", "שמין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
inductive Grade where | poor | medium | superior deriving DecidableEq
abbrev returnedGrade (personal : Bool) : Grade := if personal then .poor else .medium
abbrev gains (personal poorFirst hasSuperior : Bool) := personal && (poorFirst || hasSuperior)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 2 = ["רב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 44).take 2 = ["ורב", "ששת"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 14).take 6 = ["דאית", "ליה", "לחד", "בינונית", "ולחד", "זיבורית"] ∧
     (words.drop 27).take 4 = ["קסבר", "בשלו", "הן", "שמין"] ∧
     (words.drop 51).take 6 = ["קסבר", "בשל", "כל", "אדם", "הן", "שמין"]) ∧
    (returnedGrade p = .poor ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 73).take 4 = ["ליתי", "בעל", "בינונית", "ברישא"] ∧
     (words.drop 97).take 9 = ["דאית", "ליה", "לחד", "עידית", "ובינונית", "ואית", "ליה", "לחד", "זיבורית"]) ∧
    (gains true true s = gains true false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OpposingDebtsAndRelativeLandQuality
