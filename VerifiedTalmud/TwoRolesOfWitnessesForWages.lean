import VerifiedTalmud.Catalog
/-! 46a:1. Rav Naḥman bar Yitzḥak begins this reply on 45b. The first coordinate records the requirement of proof. The second records explicit mention when the proof establishes payment directly. In the first clause witnesses establish hiring so that the worker can swear. In the second they establish the amount payable. Only the latter kind is expressly taught. -/
namespace Talmud.TwoRolesOfWitnessesForWages
open Catalog

def words : List String := ["רישא", "וסיפא", "בראיה", "ראיה", "דלשלם", "קתני", "ראיה", "דשבועה", "לא", "קתני"]

abbrev proof896 (fixesPay : Bool) := (true, fixesPay)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 3 = ["רישא", "וסיפא", "בראיה"]) else
  false

theorem textualCase (fixes : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 3 = ["רישא", "וסיפא", "בראיה"]) ∧
    ((proof896 fixes).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases fixes <;> decide

theorem consequence (fixes : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 3).take 7 = ["ראיה", "דלשלם", "קתני", "ראיה", "דשבועה", "לא", "קתני"]) ∧
    ((proof896 fixes).2 = false ↔ (proof896 fixes).1 = true ∧ fixes = false) := by
  refine ⟨by decide, ?_⟩
  cases fixes <;> decide

end Talmud.TwoRolesOfWitnessesForWages
