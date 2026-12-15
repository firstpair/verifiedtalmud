import VerifiedTalmud.Catalog
/-! 93b:9. First flag: the change is reversible; second: the object gets a new name. Pestles are only sanded wood, yet a change by Torah law, since it cannot revert. First flag: he robbed the wool; second: it underwent an irreversible change (felt). The robber acquires it and pays as at the time of robbery. -/
namespace Talmud.PestlesAndFeltAsTorahChange
open Catalog

def words : List String := ["רב", "אשי", "אמר", "תנא", "דידן", "נמי", "שינוי", "דאורייתא", "קתני", "עצים", "ועשאן", "כלים", "בוכאני", "דהיינו", "שיפן", "צמר", "ועשאן", "בגדים", "נמטי", "דהיינו", "שינוי", "דלא", "הדר"]

abbrev torahChange (reversible : Bool) (newName : Bool) : Bool := !reversible && newName
abbrev acquires (robbed changed : Bool) : Bool := robbed && changed

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 6 = ["עצים", "ועשאן", "כלים", "בוכאני", "דהיינו", "שיפן"]) ∧
    (torahChange false true = true ∧ torahChange true n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 15).take 8 = ["צמר", "ועשאן", "בגדים", "נמטי", "דהיינו", "שינוי", "דלא", "הדר"]) ∧
    (acquires true true = true ∧ acquires r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PestlesAndFeltAsTorahChange
