import VerifiedTalmud.Catalog
/-! 149b:3. Read land literally for Rav Yosef’s objection, holding other gift conditions fixed. Measure land in integral units and assume a livelihood requires more than one unit. -/
namespace Talmud.RavYosefReservedLandObjections
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "יוסף", "ומאי", "כוונתא", "מאן", "דאמר", "מטלטלין", "קרקע", "תנן", "מאן", "דאמר", "כדי", "פרנסתו", "כל", "שהוא", "תנן"]

abbrev literalReading (land : Bool) (amount : Nat) := land = true ∧ 0 < amount

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 11 = ["מתקיף", "לה", "רב", "יוסף", "ומאי", "כוונתא", "מאן", "דאמר", "מטלטלין", "קרקע", "תנן"]) ∧
    (¬ literalReading false n) := by
  refine ⟨by decide, ?_⟩
  simp [literalReading]

theorem consequence (m : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 7 = ["מאן", "דאמר", "כדי", "פרנסתו", "כל", "שהוא", "תנן"]) ∧
    (1 < m → literalReading true 1 ∧ ¬ (m ≤ 1)) := by
  refine ⟨by decide, ?_⟩
  simp [literalReading]

end Talmud.RavYosefReservedLandObjections
