import VerifiedTalmud.Catalog
/-! 62a:15. In Asa’s message only the recipient Ben Hadad is named with two successive paternal links. The sender lies outside that chain. Two references to a father do not imply a third. The explicit chain stops with Hezion rather than connecting him to Asa. -/
namespace Talmud.AsaLetterLineage
open Catalog

def words : List String := ["א\"ה", "ה\"נ", "שאני", "התם", "דיחסינהו", "בשמייהו", "ובשמא", "דאבוהון", "והכא", "לא", "מפרש", "ואיבעית", "אימא", "יחסינהו", "בדוכתא", "אחריתי", "באבוהון", "ובאבא", "דאבוהון", "דכתיב", "(מלכים", "א", "טו,", "יח)", "וישלחם", "המלך", "אסא", "אל", "בן", "הדד", "בן", "טברימון", "בן", "חזיון", "מלך", "ארם", "היושב", "בדמשק", "לאמר"]

inductive Role where | sender | recipient | father | grandfather deriving DecidableEq
def parent : Role → Option Role
  | .recipient => some .father
  | .father => some .grandfather
  | _ => none

def inPassage (p : Person) : Bool :=
  if p = «asa» then decide ((words.drop 25).take 2 = ["המלך", "אסא"]) else
  if p = «ben-hadad-i» then decide ((words.drop 28).take 2 = ["בן", "הדד"]) else
  false

theorem textualCase (x : Role) :
    (inPassage «asa» = true ∧
     inPassage «ben-hadad-i» = true ∧
     (words.drop 24).take 10 = ["וישלחם", "המלך", "אסא", "אל", "בן", "הדד", "בן", "טברימון", "בן", "חזיון"]) ∧
    (((parent x).bind parent = some .grandfather) ↔ x = .recipient) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    (inPassage «asa» = true ∧
     inPassage «ben-hadad-i» = true ∧
     (words.drop 13).take 6 = ["יחסינהו", "בדוכתא", "אחריתי", "באבוהון", "ובאבא", "דאבוהון"] ∧
     (words.drop 28).take 6 = ["בן", "הדד", "בן", "טברימון", "בן", "חזיון"]) ∧
    ((parent .recipient).bind parent ≠ parent .recipient ∧ ((parent .recipient).bind parent).bind parent = none ∧ parent .sender = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsaLetterLineage
