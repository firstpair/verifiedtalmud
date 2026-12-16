import VerifiedTalmud.Catalog
/-! 55a:3. Rav Aḥa bar Yaakov reports Rabbi Zeira’s interpretation in paragraph two. Compare physical contact with the cover, not the direction of the hand. Before is already understood to exclude contact. Take each pair to record upward direction and contact. The two acts differ even though the analogy forces both to be off the cover. -/
namespace Talmud.UponAndBeforeTheArkCover
open Catalog

def words : List String := ["למה", "נאמר", "לאקושי", "על", "ללפני", "מה", "לפני", "דלאו", "על", "אף", "על", "דלאו", "על"]

abbrev comparison967 (upon before : Bool) := upon = before

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 0).take 2 = ["למה", "נאמר"]) else
  if p = «rav-zera» then decide ((words.drop 2).take 3 = ["לאקושי", "על", "ללפני"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 2).take 3 = ["לאקושי", "על", "ללפני"]) ∧
    (comparison967 u false ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 5).take 8 = ["מה", "לפני", "דלאו", "על", "אף", "על", "דלאו", "על"]) ∧
    (comparison967 u false → (true, u) ≠ (false, false) ∧ (true, u).2 = (false, false).2) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UponAndBeforeTheArkCover
