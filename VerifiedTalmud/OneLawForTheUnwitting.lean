import VerifiedTalmud.Catalog
/-! 68b:7. Rabbi Yehoshua ben Levi teaches his son the comparison completed on 69a. The reference class pairs excision for deliberate violation with a sin offering for inadvertent violation. The final connective points to the next verse. Under the ensuing comparison, having exactly one of the features fails to put the case in the shared class. -/
namespace Talmud.OneLawForTheUnwitting
open Catalog

def words : List String := ["ורבנן", "האי", "תורה", "אחת", "מאי", "עבדי", "ליה", "מיבעי", "להו", "לכדמקרי", "ליה", "ר'", "יהושע", "בן", "לוי", "לבריה", "תורה", "אחת", "יהיה", "לכם", "לעושה", "בשגגה", "וכתיב"]

abbrev included850 (deliberateKaret inadvertentOffering : Bool) := deliberateKaret && inadvertentOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 12).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (k s : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 7).take 9 = ["מיבעי", "להו", "לכדמקרי", "ליה", "ר'", "יהושע", "בן", "לוי", "לבריה"]) ∧
    (included850 k s = true ↔ k = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem consequence (k s : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 16).take 7 = ["תורה", "אחת", "יהיה", "לכם", "לעושה", "בשגגה", "וכתיב"]) ∧
    (k ≠ s → included850 k s = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.OneLawForTheUnwitting
