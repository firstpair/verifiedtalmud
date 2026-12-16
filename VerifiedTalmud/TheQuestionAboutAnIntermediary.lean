import VerifiedTalmud.Catalog
/-! 33b:14. The aligned explanation resumes Rabbi Yohanan’s delegation case. The thief did not perform the act personally, yet the Rabbis exempt him from payment. The translation identifies Rabbi Meir as the opposing authority. With delegation fixed, the difficulty targets only the exemption. The identity of the Rabbis is still being asked. -/
namespace Talmud.TheQuestionAboutAnIntermediary
open Catalog

def words : List String := ["אי", "בטובח", "על", "ידי", "אחר", "מאי", "טעמייהו", "דרבנן", "דפטרי", "מאן", "חכמים"]

abbrev obstacle644 (agent exempt : Bool) := agent && exempt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 5 = ["אי", "בטובח", "על", "ידי", "אחר"]) else
  if p = «rabbi-meir» then decide ((words.drop 9).take 2 = ["מאן", "חכמים"]) else
  false

theorem textualCase (a e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 9 = ["אי", "בטובח", "על", "ידי", "אחר", "מאי", "טעמייהו", "דרבנן", "דפטרי"]) ∧
    (obstacle644 a e = true ↔ a = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 2 = ["מאן", "חכמים"]) ∧
    (obstacle644 true e ≠ obstacle644 true false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheQuestionAboutAnIntermediary
