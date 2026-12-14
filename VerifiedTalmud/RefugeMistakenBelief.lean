import VerifiedTalmud.Catalog
/-! 10b:15. A true flag marks an intentional killer. Compare the belief that both are sheltered with the rule. -/
namespace Talmud.RefugeMistakenBelief
open Catalog

def words : List String := ["רבי", "אומר", "מעצמן", "הן", "גולין", "כסבורין", "הן", "אחד", "שוגג", "ואחד", "מזיד", "קולטות", "והן", "אינן", "יודעין", "שבשוגג", "קולטות", "במזיד", "אינן", "קולטות"]

abbrev believed (_intentional : Bool) := true
abbrev shelters (intentional : Bool) := !intentional

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 15).take 5 = ["שבשוגג", "קולטות", "במזיד", "אינן", "קולטות"]) ∧
    (shelters i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 7 = ["כסבורין", "הן", "אחד", "שוגג", "ואחד", "מזיד", "קולטות"]) ∧
    (believed i ≠ shelters i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RefugeMistakenBelief
