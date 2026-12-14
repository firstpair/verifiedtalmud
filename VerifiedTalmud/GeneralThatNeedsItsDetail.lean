import VerifiedTalmud.Catalog
/-! 88b:2–4. The first flag marks a substance of the earth kind, the second that it is fine or crushed. Crushed brick and lime are included as kinds of earth; flour and bran are excluded as not earth, crushed or not. The first flag marks a general term followed by a detail, the second that the general term needs the detail to be understood. Rav Mari: “cover” needs “with earth”, since it could mean covering with a vessel, and such a general term is not read as general and detail. Plain Rav Mari is taken to be the catalog’s Rav Mari [b. Rachel]. -/
namespace Talmud.GeneralThatNeedsItsDetail
open Catalog

def paragraph2 : List String := ["ומה", "ראית", "לרבות", "את", "אלו", "ולהוציא", "את", "אלו", "אחר", "שריבה", "הכתוב", "ומיעט", "מרבה", "אני", "את", "אלו", "שהן", "מין", "עפר", "ומוציא", "אני", "את", "אלו", "שאין", "מין", "עפר"]
def paragraph3 : List String := ["אימא", "וכסהו", "כלל", "עפר", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "עפר", "אין", "מידי", "אחרינא", "לא"]
def paragraph4 : List String := ["אמר", "רב", "מרי", "משום", "דהוה", "כלל", "הצריך", "לפרט", "וכל", "כלל", "הצריך", "לפרט", "אין", "דנין", "אותו", "בכלל", "ופרט"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev covers (earthKind crushed : Bool) := earthKind && crushed
abbrev onlyDetail (generalThenDetail generalNeedsDetail : Bool) := generalThenDetail && !generalNeedsDetail

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 43).take 4 = ["אמר", "רב", "מרי", "משום"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 12).take 14 = ["מרבה", "אני", "את", "אלו", "שהן", "מין", "עפר", "ומוציא", "אני", "את", "אלו", "שאין", "מין", "עפר"]) ∧
    (covers true true = true ∧ covers false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 51).take 9 = ["וכל", "כלל", "הצריך", "לפרט", "אין", "דנין", "אותו", "בכלל", "ופרט"]) ∧
    (onlyDetail true true = false ∧ onlyDetail true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.GeneralThatNeedsItsDetail
