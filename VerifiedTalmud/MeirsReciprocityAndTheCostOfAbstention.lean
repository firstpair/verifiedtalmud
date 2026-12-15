import VerifiedTalmud.Catalog
/-! 83b:1–2. Wine abstention causes distress in the proposal. For avoidance of the dead vary whether losing participation is painful. Treat the reciprocal benefit of eulogy, weeping or burial as the reason a missed opportunity matters. This models the argument without guaranteeing future conduct. -/
namespace Talmud.MeirsReciprocityAndTheCostOfAbstention
open Catalog

def paragraph1 : List String := ["דלמא", "מיין", "דאית", "לה", "צערא", "הפר", "לה", "מטומאת", "מת", "דלית", "לה", "צערא", "לא", "הפר", "לה"]
def paragraph2 : List String := ["אמרי", "טומאת", "מת", "נמי", "אית", "לה", "צערא", "דכתיב", "(קהלת", "ז,", "ב)", "והחי", "יתן", "אל", "לבו", "ותניא", "היה", "ר'", "מאיר", "אומר", "מאי", "דכתיב", "והחי", "יתן", "אל", "לבו", "דיספוד", "יספדון", "ליה", "דיבכון", "יבכון", "ליה", "דיקבר", "יקברוניה"]

def words : List String := paragraph1 ++ paragraph2
abbrev covered (wine funeralLoss : Bool) := wine || funeralLoss
abbrev lostOpportunity (abstains reciprocal : Bool) := abstains && reciprocal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 32).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 15 = ["דלמא", "מיין", "דאית", "לה", "צערא", "הפר", "לה", "מטומאת", "מת", "דלית", "לה", "צערא", "לא", "הפר", "לה"]) ∧
    ((covered true f ≠ covered false f) ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 7 = ["אמרי", "טומאת", "מת", "נמי", "אית", "לה", "צערא"] ∧
     (words.drop 31).take 4 = ["היה", "ר'", "מאיר", "אומר"] ∧
     (words.drop 41).take 8 = ["דיספוד", "יספדון", "ליה", "דיבכון", "יבכון", "ליה", "דיקבר", "יקברוניה"]) ∧
    (covered false (lostOpportunity a true) = covered true false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MeirsReciprocityAndTheCostOfAbstention
