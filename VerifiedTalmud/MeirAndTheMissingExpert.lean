import VerifiedTalmud.Catalog
/-! 27a:14. Model Rabbi Meir’s penalty as an additional bar. Even a genuine blemish leaves the animal forbidden if it was slaughtered without an expert ruling. A case lacking a genuine blemish cannot distinguish the extra sanction from a rule based on the blemish alone. -/
namespace Talmud.MeirAndTheMissingExpert
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "מתניתין", "נמי", "דיקא", "דקתני", "ר'", "מאיר", "אומר", "הואיל", "ונשחט", "שלא", "על", "פי", "מומחה", "אסור", "שמע", "מינה", "קנסא", "הוא", "דקא", "קניס", "שמע", "מינה"]

def available (blemish authorized : Bool) := blemish && authorized

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["מאיר"]) else
  false

theorem textualCase (blemish authorized : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 7 = ["הואיל", "ונשחט", "שלא", "על", "פי", "מומחה", "אסור"]) ∧
    (available blemish authorized ≠ blemish ↔ blemish = true ∧ authorized = false) := by
  refine ⟨by decide, ?_⟩
  cases blemish <;> cases authorized <;> decide

theorem consequence (blemish : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 6 = ["שמע", "מינה", "קנסא", "הוא", "דקא", "קניס"]) ∧
    (available blemish true = available blemish false ↔ blemish = false) := by
  refine ⟨by decide, ?_⟩
  cases blemish <;> decide

end Talmud.MeirAndTheMissingExpert
