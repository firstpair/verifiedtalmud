import VerifiedTalmud.Catalog
/-! 2a:4. The first flag marks a clause that states its reason, the second a clause taught in the mishna. Both clauses are taught, so the distinction must lie elsewhere. Rav Yosef opens with the oath “Master of Abraham”. The clause that does not state its reason depends on the one that does. -/
namespace Talmud.MasterOfAbrahamAndTheLinkedClauses
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "מריה", "דאברהם", "תלי", "תניא", "בדלא", "תניא", "הי", "תניא", "והי", "לא", "תניא", "הא", "תניא", "והא", "תניא", "אלא", "תלי", "תניא", "דמפרש", "טעמא", "בדתניא", "דלא", "מפרש", "טעמא"]

abbrev dependent (statesReason taught : Bool) : Bool := taught && !statesReason

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abraham» then decide ((words.drop 3).take 2 = ["מריה", "דאברהם"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 9).take 9 = ["הי", "תניא", "והי", "לא", "תניא", "הא", "תניא", "והא", "תניא"]) ∧
    (dependent r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 21).take 6 = ["דמפרש", "טעמא", "בדתניא", "דלא", "מפרש", "טעמא"]) ∧
    (dependent false true = true ∧ dependent true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MasterOfAbrahamAndTheLinkedClauses
