import VerifiedTalmud.Catalog
/-! 11b:1–2. Group the three ordinary forms of hullin together. The other form is lahullin. Follow the attribution of the opening clause alone to Rabbi Meir. -/
namespace Talmud.NonSacredFoodAndNegatedEating
open Catalog

def paragraph1 : List String := ["תניא", "חולין", "החולין", "כחולין", "בין", "שאוכל", "לך", "ובין", "שלא", "אוכל", "לך", "מותר", "לחולין", "שאוכל", "לך", "אסור", "לחולין", "לא", "אוכל", "לך", "מותר"]
def paragraph2 : List String := ["רישא", "מני", "רבי", "מאיר", "היא", "דלית", "ליה", "מכלל", "לאו", "אתה", "שומע", "הין"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden (prefixed eats : Bool) := prefixed && eats

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 9 = ["לחולין", "שאוכל", "לך", "אסור", "לחולין", "לא", "אוכל", "לך", "מותר"]) ∧
    (forbidden p true ≠ forbidden p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 12 = ["רישא", "מני", "רבי", "מאיר", "היא", "דלית", "ליה", "מכלל", "לאו", "אתה", "שומע", "הין"]) ∧
    (forbidden false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NonSacredFoodAndNegatedEating
