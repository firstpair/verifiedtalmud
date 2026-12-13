import VerifiedTalmud.Catalog
import VerifiedTalmud.TentBlessing
/-! Sanhedrin 105b:13–14. Use the comparison group from Nazir
23b. Encode the choice between resemblance and superiority by a common
interpretive rule and test what follows if a superior reading is excluded
for the tent blessing. No ranking of persons is inferred. -/
namespace Talmud.BlessingParallel
open Catalog

def tent : List String := ["תבורך", "מנשים", "יעל", "אשת", "חבר", "הקיני", "מנשים", "באהל", "תבורך"]

inductive Reading where | like | above
def parallelPassage (p q : Person) :=
  (p = «king-solomon» ∧ q = «king-david») ∨ TentBlessing.compared p q
def uniform (r : Person → Person → Reading) :=
  ∀ p q, parallelPassage p q → r p q = r «king-solomon» «king-david»
theorem model (p : Person) : parallelPassage «yael» p ↔ p ∈ [«sarah»,«rebecca»,«rachel»,«leah»] := by
  simp [parallelPassage,TentBlessing.compared,show «yael» ≠ «king-solomon» by decide]
theorem infer (r : Person → Person → Reading) (h : uniform r)
    (a : r «yael» «sarah» ≠ .above) : r «king-solomon» «king-david» = .like := by
  rw [h _ _ ((model _).mpr (by simp))] at a
  cases t : r «king-solomon» «king-david» <;> simp_all
theorem transfer (r : Person → Person → Reading) (h : uniform r)
    (a : r «king-solomon» «king-david» = .like) (p : Person) (b : TentBlessing.compared «yael» p) :
    r «yael» p = .like := (h _ _ (.inr b)).trans a
def wife (p q : Person) := p = «yael» ∧ q = «heber-the-kenite»
theorem twoRoles (p : Person) (h : wife «yael» p) : ¬parallelPassage «yael» p := by
  rw [h.2,model]
  decide

end Talmud.BlessingParallel
