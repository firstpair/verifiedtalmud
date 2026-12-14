import VerifiedTalmud.Catalog
/-! 7b:5. The flag records that the receipt was produced while the father was alive. The speaker has no catalog entry and is not named in the theorem. The ruling follows Rav Ḥama in this case as well. The model covers only the inference from delay. -/
namespace Talmud.ReceiptAfterFatherDeath
open Catalog

def words : List String := ["מר", "זוטרא", "בריה", "דרב", "מרי", "אמר", "בהא", "נמי", "הלכתא", "כרב", "חמא", "דאם", "איתא", "דתברא", "מעליא", "הוא", "איבעי", "ליה", "לאפוקי", "בחיי", "אבוהון", "ומדלא", "אפקיה", "שמע", "מינה", "זיופי", "זייפיה:"]

abbrev suspect (producedInLifetime : Bool) := !producedInLifetime

def inPassage (p : Person) : Bool :=
  if p = «rav-hama» then decide ((words.drop 9).take 2 = ["כרב", "חמא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-hama» = true ∧
     (words.drop 16).take 5 = ["איבעי", "ליה", "לאפוקי", "בחיי", "אבוהון"]) ∧
    (suspect p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-hama» = true ∧
     (words.drop 21).take 6 = ["ומדלא", "אפקיה", "שמע", "מינה", "זיופי", "זייפיה:"]) ∧
    (suspect true = false ∧ (suspect p = false ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ReceiptAfterFatherDeath
