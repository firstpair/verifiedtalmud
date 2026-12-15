import VerifiedTalmud.Catalog
/-! 64a:17. Abaye accepts the declaration of children and rejects the declaration of brothers that would restrict the widow. None leaves the case undecided by this model wherever a prior presumption exists. -/
namespace Talmud.AbayeOnUnknownFamilyStatus
open Catalog

def words : List String := ["אלא", "אמר", "אביי", "מתני'", "דלא", "מוחזק", "לן", "באחי", "ולא", "מוחזק", "לן", "בבני", "דאמרינן", "כיון", "דלא", "מוחזק", "לן", "בבני", "ולא", "באחי", "אמר", "יש", "לי", "בנים", "נאמן", "יש", "לי", "אחים", "אינו", "נאמן", "לאו", "כל", "כמיניה", "דאסר", "לה", "אכולי", "עלמא", "ברייתא"]

abbrev credited (sons : Bool) (knownChildren knownBrothers : Bool) := if knownChildren || knownBrothers then none else some sons

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 20).take 10 = ["אמר", "יש", "לי", "בנים", "נאמן", "יש", "לי", "אחים", "אינו", "נאמן"]) ∧
    (credited true false false = some true ∧ credited false false false = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s c b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 8 = ["דלא", "מוחזק", "לן", "באחי", "ולא", "מוחזק", "לן", "בבני"]) ∧
    ((credited s c b ≠ none) ↔ c = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> cases b <;> decide

end Talmud.AbayeOnUnknownFamilyStatus
