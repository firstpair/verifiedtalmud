import VerifiedTalmud.Catalog
/-! 57a:10. The aligned reading identifies Rav Yehuda as transmitter and Shmuel as his source. Model one prior inspection per step in the stated sequence. After n completed pairs the next step requires another inspection. This is a counting model of the text. -/
namespace Talmud.TheOrderOfCrossingTheField
open Catalog

def words : List String := ["בית", "הפרס", "א\"ר", "יהודה", "א\"ר", "שמואל", "מנפח", "אדם", "בית", "הפרס", "והולך"]

abbrev chainOfReport := («rav-yehudah-b-yechezkel»,«shmuel-(amora)»)
abbrev precedesStep (inspected steps : Nat) := steps ≤ inspected

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["א\"ר", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 2 = ["א\"ר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["א\"ר", "יהודה", "א\"ר", "שמואל"]) ∧
    (chainOfReport.1 = «rav-yehudah-b-yechezkel» ∧ chainOfReport.2 = «shmuel-(amora)» ∧ chainOfReport.1 ≠ chainOfReport.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 5 = ["מנפח", "אדם", "בית", "הפרס", "והולך"]) ∧
    (¬ precedesStep n (n+1) ∧ precedesStep (n+1) (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold precedesStep; omega

end Talmud.TheOrderOfCrossingTheField
