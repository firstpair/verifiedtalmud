import VerifiedTalmud.Catalog
import VerifiedTalmud.NutsAndEvasion
/-! 54a:16. Use the baraita continuing on 54b. In the imported comparison i means intentional breaking and d means nullification. Import the 54b comparison with Rabbi Yose. Agreement on intentional breaking does not settle the earlier internal objection. -/
namespace Talmud.YehudaIntroducesTheRabbinicContrast
open Catalog

def words : List String := ["ורמי", "דר'", "יהודה", "אדרבי", "יהודה", "בדרבנן", "דתניא"]

abbrev rule := Talmud.NutsAndEvasion.comparison

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["אדרבי", "יהודה"]) else
  false

theorem textualCase (i d : Prop) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["ורמי", "דר'", "יהודה", "אדרבי", "יהודה", "בדרבנן"]) ∧
    (rule «rabbi-yehudah-b-ilai» i d ↔ ¬ d) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [rule,Talmud.NutsAndEvasion.comparison,h]

theorem consequence (i d : Prop) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 2 = ["בדרבנן", "דתניא"]) ∧
    ((rule «rabbi-yehudah-b-ilai» i d ∧ (d ↔ ¬i)) ↔ i ∧ ¬ d) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  simpa only [rule,Talmud.NutsAndEvasion.comparison,h, false_and, false_or, true_and] using Talmud.NutsAndEvasion.intersection i d

end Talmud.YehudaIntroducesTheRabbinicContrast
