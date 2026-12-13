import VerifiedTalmud.Catalog
/-! 26b:5. Given etrogim in the morning, observation of etrogim at the libation singles out the morning over the afternoon only if afternoon availability is excluded. That timing premise is explicit in the model. If both times allow etrogim the report cannot distinguish the two. Conversely, identical predictions for the two times require afternoon availability in this model. -/
namespace Talmud.AshisEvidenceFromTheEtrogim
open Catalog

def words : List String := ["אמר", "רב", "אשי", "אף", "אנן", "נמי", "תנינא", "ולמנסך", "אומר", "לו", "הגבה", "ידיך", "שפעם", "אחד", "נסך", "על", "גבי", "רגליו", "ורגמוהו", "כל", "העם", "באתרוגיהן", "שמע", "מינה"]

def compatible (morning afternoonHasEtrog : Bool) := morning || afternoonHasEtrog

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 18).take 6 = ["ורגמוהו", "כל", "העם", "באתרוגיהן", "שמע", "מינה"]) ∧
    ((compatible true a = true ∧ compatible false a = false) ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 5 = ["ולמנסך", "אומר", "לו", "הגבה", "ידיך"] ∧
     (words.drop 21).take 1 = ["באתרוגיהן"]) ∧
    (compatible true a = compatible false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AshisEvidenceFromTheEtrogim
