import VerifiedTalmud.Catalog
/-! 18a:15–16. The flag records that he has decided to divorce her. The tanna concerned is abbreviated in the text and is not modeled. Count the days between writing and signing. Zero means immediately. -/
namespace Talmud.BillValidImmediately
open Catalog

def paragraph15 : List String := ["ר\"ש", "מכשיר:", "אמר", "רבא", "מאי", "טעמא", "דר\"ש", "קסבר", "כיון", "שנתן", "עיניו", "לגרשה", "שוב", "אין", "לו", "פירות"]
def paragraph16 : List String := ["אמר", "ריש", "לקיש", "לא", "הכשיר", "ר\"ש", "אלא", "לאלתר", "אבל", "מכאן", "ועד", "עשרה", "ימים", "לא"]

def words : List String := paragraph15 ++ paragraph16
abbrev husbandProduce (decided : Bool) := !decided
abbrev valid (days : Nat) : Bool := decide (days = 0)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 8 = ["כיון", "שנתן", "עיניו", "לגרשה", "שוב", "אין", "לו", "פירות"]) ∧
    (husbandProduce d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 22).take 2 = ["אלא", "לאלתר"] ∧
     (words.drop 24).take 6 = ["אבל", "מכאן", "ועד", "עשרה", "ימים", "לא"]) ∧
    (valid 0 = true ∧ valid 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BillValidImmediately
