import VerifiedTalmud.Catalog
/-! 77a:7. The flag records that a physician would cut the flesh away. Under a single criterion the classification varies only with the physician’s practice. -/
namespace Talmud.SurgeonCutsCriterion
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרבא", "מתלקט", "מה", "מתרוסס", "מהו", "מתמסמס", "מהו", "היכי", "דמי", "מתמסמס", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "כל", "שהרופא", "קודרו"]

abbrev decayed (surgeonCuts : Bool) := surgeonCuts

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 14).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 18).take 3 = ["כל", "שהרופא", "קודרו"]) ∧
    (decayed c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 9).take 3 = ["היכי", "דמי", "מתמסמס"]) ∧
    (decayed a ≠ decayed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SurgeonCutsCriterion
