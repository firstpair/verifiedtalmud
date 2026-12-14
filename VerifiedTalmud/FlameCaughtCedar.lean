import VerifiedTalmud.Catalog
/-! 41b:18–19. A false flag marks the bent flame of Abaye’s second case, taken here as the valid one, following the usual explanation. A true flag marks a flame that shoots upward, taken here as the case where another strip must be brought. The assignment of the two cases is an assumption of the model. -/
namespace Talmud.FlameCaughtCedar
open Catalog

def paragraph18 : List String := ["א\"ר", "חנין", "אמר", "רב", "עץ", "ארז", "ושני", "תולעת", "שקלטתן", "שלהבת", "כשרה", "מיתיבי", "נתהבהב", "הלשון", "מביא", "לשון", "אחר", "ומקדש"]
def paragraph19 : List String := ["אמר", "אביי", "ל\"ק", "כאן", "בקולחת", "כאן", "בנכפפת"]

def words : List String := paragraph18 ++ paragraph19
abbrev valid (shootsUp : Bool) := !shootsUp

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 3 = ["אמר", "רב", "עץ"]) else
  if p = «abaye» then decide ((words.drop 18).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 3 = ["שקלטתן", "שלהבת", "כשרה"]) ∧
    (valid false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 4 = ["כאן", "בקולחת", "כאן", "בנכפפת"]) ∧
    (valid s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FlameCaughtCedar
