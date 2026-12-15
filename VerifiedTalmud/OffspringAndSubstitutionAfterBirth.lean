import VerifiedTalmud.Catalog
/-! 11a:2. Under the attribution to Yehuda the inference distinguishes the offspring before and after birth. The competing rule excludes offspring throughout. Only after birth do these two predictions diverge. -/
namespace Talmud.OffspringAndSubstitutionAfterBirth
open Catalog

def words : List String := ["בולדי", "קדשים", "במעי", "אמן", "הוא", "דלא", "עבדין", "תמורה", "הא", "אבראי", "עבדי", "והא", "תנן", "אין", "הוולדות", "עושין", "תמורה", "הא", "מני", "רבי", "יהודה", "היא"]

abbrev substitution (yehudah born : Bool) := yehudah && born

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 9 = ["במעי", "אמן", "הוא", "דלא", "עבדין", "תמורה", "הא", "אבראי", "עבדי"]) ∧
    (substitution true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 4 = ["אין", "הוולדות", "עושין", "תמורה"] ∧
     (words.drop 17).take 5 = ["הא", "מני", "רבי", "יהודה", "היא"]) ∧
    ((substitution true b ≠ substitution false b) ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OffspringAndSubstitutionAfterBirth
