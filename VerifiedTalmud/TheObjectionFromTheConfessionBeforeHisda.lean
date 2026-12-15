import VerifiedTalmud.Catalog
/-! 17a:11. Fix the other transgression and the reported death. Test only whether the case lies outside the heresy category. Take the inference from her description as a premise of the reply, without asserting an independent diagnosis. -/
namespace Talmud.TheObjectionFromTheConfessionBeforeHisda
open Catalog

def words : List String := ["איכא", "דאמרי", "ממינות", "אין", "מעבירה", "לא", "והא", "ההיא", "דאתאי", "קמיה", "דרב", "חסדא", "וא\"ל", "[ר\"ח", "זוידו", "לה", "זוודתא]", "ומתה", "מדקאמרה", "קלה", "שבקלות", "מכלל", "דמינות", "נמי", "הויא", "בה"]

abbrev counterexample (death heresy : Bool) := death && !heresy
abbrev consulted := «rav-chisda»

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 10).take 2 = ["דרב", "חסדא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 2).take 4 = ["ממינות", "אין", "מעבירה", "לא"] ∧
     (words.drop 8).take 4 = ["דאתאי", "קמיה", "דרב", "חסדא"] ∧
     (words.drop 17).take 1 = ["ומתה"]) ∧
    (consulted = «rav-chisda» ∧ (counterexample true h = true ↔ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 18).take 8 = ["מדקאמרה", "קלה", "שבקלות", "מכלל", "דמינות", "נמי", "הויא", "בה"]) ∧
    (counterexample d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheObjectionFromTheConfessionBeforeHisda
