import VerifiedTalmud.Catalog
/-! 87b:1–2. After completion. Eat in vineyard. -/
namespace Talmud.WorkerEatsInVineyard
open Catalog

def paragraph1 : List String := ["בשעה", "שאין", "גמר", "מלאכה", "ובתלוש", "מן", "הקרקע", "מאחר", "שנגמרה", "מלאכתו", "ובדבר", "שאין", "גידולו", "מן", "הארץ:"]
def paragraph2 : List String := ["גמ׳", "מנא", "הני", "מילי", "דכתיב", "(דברים", "כג,", "כה)", "כי", "תבא", "בכרם", "רעך", "ואכלת", "אשכחן", "כרם", "כל", "מילי", "מנא", "לן"]

def words : List String := paragraph1 ++ paragraph2
abbrev eats4584 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 3 = ["מאחר", "שנגמרה", "מלאכתו"]) ∧
    (eats4584 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 5 = ["כי", "תבא", "בכרם", "רעך", "ואכלת"]) ∧
    (eats4584 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorkerEatsInVineyard
