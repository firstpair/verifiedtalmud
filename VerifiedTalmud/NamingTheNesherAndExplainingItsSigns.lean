import VerifiedTalmud.Catalog
/-! 60b:16. The objection runs into 61a:1. Abaye there distinguishes naming the nesher from explaining its signs. Hold a named bird and the absence of an explicit explanation fixed. The final flag equates naming with giving an explicit classification rule. Compare the force of the objection with that premise present and absent. -/
namespace Talmud.NamingTheNesherAndExplainingItsSigns
open Catalog

def words : List String := ["סימני", "העוף", "לא", "נאמרו:", "ולא", "והתניא", "(ויקרא", "יא,", "יג)", "נשר"]

abbrev objection1633 (named explained identify : Bool) := named && !explained && identify
def inPassage (p : Person) : Bool := [«abaye»].contains p

theorem textualCase (i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["סימני", "העוף", "לא", "נאמרו:"] ∧
     (words.drop 9).take 1 = ["נשר"]) ∧
    (objection1633 true false i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (n e : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 6 = ["ולא", "והתניא", "(ויקרא", "יא,", "יג)", "נשר"]) ∧
    (objection1633 n e true ≠ objection1633 n e false ↔ n = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases e <;> decide

end Talmud.NamingTheNesherAndExplainingItsSigns
