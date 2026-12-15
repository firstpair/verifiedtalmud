import VerifiedTalmud.Catalog
/-! 3a:1. Record the absence of action and retention by the owner as the two grounds. Restrict their identification to this discussion. Use the identification of the two grounds in the gloss. Likewise marks agreement on this point. -/
namespace Talmud.LikewiseRavNahmanOnWitnesses
open Catalog

def words : List String := ["מאי", "ניהו", "דלא", "עשו", "מעשה", "היינו", "דרבה", "אימא", "וכן", "אמר", "ר\"נ"]

abbrev grounds (noAct retained : Bool) := (noAct, retained)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 1 = ["דרבה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 2 = ["אמר", "ר\"נ"]) else
  false

theorem textualCase (a r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 5 = ["דלא", "עשו", "מעשה", "היינו", "דרבה"]) ∧
    (grounds a r = (a,a) ↔ a = r) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (a r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 6 = ["היינו", "דרבה", "אימא", "וכן", "אמר", "ר\"נ"]) ∧
    (a = r → ¬ ((grounds a r).1 = true ∧ (grounds a r).2 = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.LikewiseRavNahmanOnWitnesses
