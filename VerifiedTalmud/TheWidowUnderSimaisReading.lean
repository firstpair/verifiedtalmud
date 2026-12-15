import VerifiedTalmud.Catalog
/-! 68a:5. Restrict the test to the impediment in Rabbi Akiva’s position as qualified in this answer. The proposed reading with Rabbi Simai treats the widow and High Priest as the exceptional case where this impediment does not prevent betrothal. -/
namespace Talmud.TheWidowUnderSimaisReading
open Catalog

def words : List String := ["ולר\"ע", "דאמר", "אין", "קידושין", "תופסין", "בחייבי", "לאוין", "כי", "תהיין", "במאי", "מוקים", "באלמנה", "לכ\"ג", "וכר'", "סימאי"]

abbrev barred (negative exceptionCase : Bool) := negative && !exceptionCase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ולר\"ע"]) else
  if p = «rebbi-simai» then decide ((words.drop 13).take 2 = ["וכר'", "סימאי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 2).take 5 = ["אין", "קידושין", "תופסין", "בחייבי", "לאוין"]) ∧
    (barred true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 11).take 4 = ["באלמנה", "לכ\"ג", "וכר'", "סימאי"]) ∧
    (barred true true = false ∧ barred true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWidowUnderSimaisReading
