import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 21a:14–15. The paragraph cites a verse for David and one for Job. Ezekiel’s scroll written front and back is the third verse. -/
namespace Talmud.SaidButNotExplained
open Catalog

def paragraph14 : List String := ["אמרו", "דוד", "ולא", "פירשו", "דכתיב", "לכל", "תכלה", "ראיתי", "קץ", "רחבה", "מצותך", "מאד", "אמרו", "איוב", "ולא", "פירשו", "דכתיב", "(איוב", "יא,", "ט)", "ארוכה", "מארץ", "מדה", "ורחבה", "מני", "ים"]
def paragraph15 : List String := ["אמרו", "יחזקאל", "ולא", "פירשו", "דכתיב", "(יחזקאל", "ב,", "י)", "ויפרש", "אותה", "לפני", "והיא", "כתובה", "פנים", "ואחור", "וכתוב", "אליה", "קינים", "והגה", "והי"]

def words : List String := paragraph14 ++ paragraph15
abbrev saidWithoutExplaining (p : Person) : Bool := decide (p = «king-david» ∨ p = «job-of-uz» ∨ p = «ezekiel»)

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 1).take 1 = ["דוד"]) else
  if p = «job-of-uz» then decide ((words.drop 13).take 1 = ["איוב"]) else
  if p = «ezekiel» then decide ((words.drop 27).take 1 = ["יחזקאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((paragraph14.drop 17).take 1 = ["(איוב"]) else
  false

theorem textualCase  :
    (participant «book-of-job» = true) ∧
    ((inPassage «king-david» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 0).take 4 = ["אמרו", "דוד", "ולא", "פירשו"] ∧
     (words.drop 12).take 4 = ["אמרו", "איוב", "ולא", "פירשו"]) ∧
    (saidWithoutExplaining «king-david» = true ∧ saidWithoutExplaining «job-of-uz» = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «book-of-job» = true) ∧
    ((inPassage «king-david» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 26).take 4 = ["אמרו", "יחזקאל", "ולא", "פירשו"]) ∧
    (saidWithoutExplaining «ezekiel» = true ∧ (decide («king-david» = «ezekiel»)) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaidButNotExplained
