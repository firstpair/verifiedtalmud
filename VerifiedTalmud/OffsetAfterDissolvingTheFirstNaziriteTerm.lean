import VerifiedTalmud.Catalog
/-! 17b:7–8. Assume dissolution of the first vow before sacrifice. Measure the end of the second thirty-day window relative to the thirty days served. Use equal thirty-day terms in this objection without deciding the later response. -/
namespace Talmud.OffsetAfterDissolvingTheFirstNaziriteTerm
open Catalog

def paragraph7 : List String := ["מיתיבי", "מי", "שנזר", "שתי", "נזירות", "מנה", "את", "הראשונה", "והפריש", "קרבן", "ונשאל", "עליה", "עלתה", "לו", "שניה", "בראשונה"]
def paragraph8 : List String := ["היכי", "דמי", "אילימא", "דאמר", "הריני", "נזיר", "היום", "הריני", "נזיר", "למחר", "אמאי", "עלתה", "לו", "שניה", "בראשונה", "הא", "איכא", "יומא", "יתירא", "אלא", "פשיטא", "דאמר", "הריני", "נזיר", "היום", "הריני", "נזיר", "היום"]

def words : List String := paragraph7 ++ paragraph8
abbrev unserved (offset : Nat) := (offset + 30) - 30

theorem textualCase  :
    ((words.drop 5).take 11 = ["מנה", "את", "הראשונה", "והפריש", "קרבן", "ונשאל", "עליה", "עלתה", "לו", "שניה", "בראשונה"] ∧
     (words.drop 31).take 4 = ["הא", "איכא", "יומא", "יתירא"]) ∧
    (unserved 1 = 1 ∧ unserved 0 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    ((words.drop 35).take 9 = ["אלא", "פשיטא", "דאמר", "הריני", "נזיר", "היום", "הריני", "נזיר", "היום"]) ∧
    (unserved d = 0 ↔ d = 0) := by
  refine ⟨by decide, ?_⟩
  unfold unserved
  omega

end Talmud.OffsetAfterDissolvingTheFirstNaziriteTerm
