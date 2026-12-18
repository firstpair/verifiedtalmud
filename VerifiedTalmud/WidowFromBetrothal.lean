import VerifiedTalmud.Catalog
/-! 59a:8–9. The flag says whether widowed from betrothal. It is like a divorcée, forbidden either way. -/
namespace Talmud.WidowFromBetrothal
open Catalog

def paragraph8 : List String := ["גמ׳", "תנו", "רבנן", "(ויקרא", "כא,", "יד)", "אלמנה", "לא", "יקח", "בין", "אלמנה", "מן", "האירוסין", "בין", "אלמנה", "מן", "הנישואין", "פשיטא", "מהו", "דתימא", "לילף", "אלמנה", "אלמנה", "מתמר", "מה", "להלן", "מן", "הנישואין", "אף", "כאן", "מן", "הנישואין", "קמ\"ל"]
def paragraph9 : List String := ["ואימא", "הכי", "נמי", "דומיא", "דגרושה", "מה", "גרושה", "בין", "מן", "הנישואין", "בין", "מן", "האירוסין", "אף", "אלמנה", "בין", "מן", "האירוסין", "בין", "מן", "הנישואין:"]

def words : List String := paragraph8 ++ paragraph9
abbrev forbidden2643 (fromBetrothal : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 6).take 11 = ["אלמנה", "לא", "יקח", "בין", "אלמנה", "מן", "האירוסין", "בין", "אלמנה", "מן", "הנישואין"]) ∧
    (forbidden2643 true = true ∧ forbidden2643 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 2 = ["דומיא", "דגרושה"]) ∧
    (forbidden2643 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowFromBetrothal
