import VerifiedTalmud.Catalog
/-! 77a:14. The aligned text identifies Laban speaking to Jacob. Following the interpretation on 77b, distinguish deprivation from taking additional wives. Only deprivation without rivals separates this reading from a single warning against rivals. The second conditional is read as an additional warning. Avoiding either one alone is insufficient. -/
namespace Talmud.TheTwoConditionsInLabansWarning
open Catalog

def words : List String := ["תשמיש", "המטה", "דאיקרי", "ענוי", "מנא", "לן", "דכתיב", "(בראשית", "לא,", "נ)", "אם", "תענה", "את", "בנותי", "ואם", "תקח", "נשים"]

abbrev breach971 (deprive rivals : Bool) := deprive || rivals

def inPassage (p : Person) : Bool :=
  if p = «laban» then decide ((words.drop 12).take 2 = ["את", "בנותי"]) else
  if p = «jacob» then decide ((words.drop 10).take 2 = ["אם", "תענה"]) else
  false

theorem textualCase (d r : Bool) :
    (inPassage «laban» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 10).take 7 = ["אם", "תענה", "את", "בנותי", "ואם", "תקח", "נשים"]) ∧
    (breach971 d r ≠ r ↔ d = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence (d r : Bool) :
    (inPassage «laban» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 14).take 3 = ["ואם", "תקח", "נשים"]) ∧
    (breach971 d r = false ↔ d = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.TheTwoConditionsInLabansWarning
