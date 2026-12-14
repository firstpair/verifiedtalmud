import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 74a:3–5. The first flag records that wounding a limb would have sufficed. The second is fixed to false, his view that lethal force is then not allowed. This is the alternative the passage rejects as leaving the verse without a case. -/
namespace Talmud.PursuerLimbOption
open Catalog

def paragraph3 : List String := ["מאי", "טעמא", "דרבי", "יונתן", "בן", "שאול", "דכתיב", "(שמות", "כא,", "כב)", "וכי", "ינצו", "אנשים", "(יחדו)", "וגו'", "וא\"ר", "אלעזר", "במצות", "שבמיתה", "הכתוב", "מדבר", "דכתיב", "(שמות", "כא,", "כג)", "ואם", "אסון", "יהיה", "ונתתה", "נפש", "תחת", "נפש", "ואפ\"ה", "אמר", "רחמנא", "ולא", "יהיה", "אסון", "ענוש", "יענש"]
def paragraph4 : List String := ["אי", "אמרת", "בשלמא", "יכול", "להציל", "באחד", "מאבריו", "לא", "ניתן", "להצילו", "בנפשו", "היינו", "דמשכחת", "לה", "דיענש", "כגון", "שיכול", "להציל", "באחד", "מאבריו"]
def paragraph5 : List String := ["אלא", "אי", "אמרת", "יכול", "להציל", "באחד", "מאבריו", "נמי", "ניתן", "להצילו", "בנפשו", "היכי", "משכחת", "לה", "דיענש"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev liable (couldUseLimb lethalStillAllowed : Bool) := couldUseLimb && !lethalStillAllowed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan-b-shaul» then decide ((words.drop 3).take 3 = ["יונתן", "בן", "שאול"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yonatan-b-shaul» = true ∧
     (words.drop 0).take 6 = ["מאי", "טעמא", "דרבי", "יונתן", "בן", "שאול"] ∧
     (words.drop 51).take 9 = ["היינו", "דמשכחת", "לה", "דיענש", "כגון", "שיכול", "להציל", "באחד", "מאבריו"]) ∧
    (liable c false = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yonatan-b-shaul» = true ∧
     (words.drop 71).take 4 = ["היכי", "משכחת", "לה", "דיענש"]) ∧
    (liable c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PursuerLimbOption
