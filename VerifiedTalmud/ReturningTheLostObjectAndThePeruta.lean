import VerifiedTalmud.Catalog
/-! 33b:6. In the first anonymous position in the dispute between Rabbi Ammi and Rabbi Assi, the relevant benefit to the finder is the possible saving of a peruta. Reversing the direction of a one-way prohibition matters only if there is such a saving. If an equal cost eliminated the incidental saving, that would remove this specific objection exactly when the finder is barred from benefit and would otherwise save the coin. This is a counterfactual about the argument only. -/
namespace Talmud.ReturningTheLostObjectAndThePeruta
open Catalog

def words : List String := ["מחזיר", "לו", "את", "אבידתו", "פליגי", "בה", "רבי", "אמי", "ורבי", "אסי", "חד", "אמר", "לא", "שנו", "אלא", "בשנכסי", "מחזיר", "אסורין", "על", "בעל", "אבידה", "דכי", "מהדר", "ליה", "מידעם", "דנפשיה", "קא", "מהדר", "ליה", "אבל", "נכסי", "בעל", "אבידה", "אסורין", "על", "מחזיר", "לא", "קא", "מהדר", "ליה", "דקא", "מהני", "ליה", "פרוטה", "דרב", "יוסף"]

def obstruction (benefitBarred savesCoin : Bool) := benefitBarred && savesCoin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 6).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 8).take 2 = ["ורבי", "אסי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 44).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 5 = ["מידעם", "דנפשיה", "קא", "מהדר", "ליה"] ∧
     (words.drop 40).take 6 = ["דקא", "מהני", "ליה", "פרוטה", "דרב", "יוסף"]) ∧
    (obstruction b s ≠ obstruction (!b) s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (b s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 29).take 7 = ["אבל", "נכסי", "בעל", "אבידה", "אסורין", "על", "מחזיר"] ∧
     (words.drop 43).take 3 = ["פרוטה", "דרב", "יוסף"]) ∧
    (obstruction b s ≠ obstruction b false ↔ b = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.ReturningTheLostObjectAndThePeruta
