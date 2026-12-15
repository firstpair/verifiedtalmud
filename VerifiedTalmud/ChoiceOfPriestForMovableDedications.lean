import VerifiedTalmud.Catalog
/-! 28a:17. Limit the model to dedicated movables and a chosen recipient. Apply the same eligibility rule to both candidates without modeling actual delivery. -/
namespace Talmud.ChoiceOfPriestForMovableDedications
open Catalog

def words : List String := ["א\"ר", "חייא", "בר", "אבין", "החרים", "מטלטלין", "נותנן", "לכל", "כהן", "שירצה", "שנאמר", "כל", "חרם", "בישראל"]

abbrev available (priest selected : Bool) := priest && selected
abbrev authority := «rav-hiyya-b-avin»

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 1).take 3 = ["חייא", "בר", "אבין"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 0).take 10 = ["א\"ר", "חייא", "בר", "אבין", "החרים", "מטלטלין", "נותנן", "לכל", "כהן", "שירצה"]) ∧
    (authority = «rav-hiyya-b-avin» ∧ (available p true = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 6).take 4 = ["נותנן", "לכל", "כהן", "שירצה"]) ∧
    (available true a = available true b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ChoiceOfPriestForMovableDedications
