import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 40a:14–15. The flags mark the Levites and the nazirite each shaving with a razor. Each alone can be refuted; the feature common to both carries the inference. The second flag marks a stringency shared by the Levites and the nazirite that the leper lacks. If there is one, the common-feature inference falls. -/
namespace Talmud.CommonDenominatorOfRazor
open Catalog

def paragraph14 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהם", "שהן", "טעונין", "תגלחת", "ותגלחתן", "בתער", "אף", "אני", "אביא", "את", "המצורע", "שהוא", "טעון", "תגלחת", "ותגלחתו", "בתער"]
def paragraph15 : List String := ["א\"ל", "רבא", "מברניש", "לרב", "אשי", "וליפרוך", "מה", "להצד", "השוה", "שבהן", "שכן"]

def words : List String := paragraph14 ++ paragraph15
abbrev learnedForLeper (levitesUseRazor naziriteUsesRazor : Bool) := levitesUseRazor && naziriteUsesRazor
abbrev derivationStands (common sharedStringency : Bool) := common && !sharedStringency

def inPassage (p : Person) : Bool :=
  if p = «rava-of-barnish» then decide ((words.drop 31).take 2 = ["רבא", "מברניש"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (l n : Bool) :
    (inPassage «rava-of-barnish» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 8 = ["הצד", "השוה", "שבהם", "שהן", "טעונין", "תגלחת", "ותגלחתן", "בתער"]) ∧
    (learnedForLeper l n = true ↔ l = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava-of-barnish» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 35).take 6 = ["וליפרוך", "מה", "להצד", "השוה", "שבהן", "שכן"]) ∧
    (derivationStands true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CommonDenominatorOfRazor
