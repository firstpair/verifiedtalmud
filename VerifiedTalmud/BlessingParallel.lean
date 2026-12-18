import VerifiedTalmud.CatalogAdditions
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
def source105b13 : List String := ["א\"ל", "רבא", "לרבה", "בר", "מרי", "כתיב", "(מלכים", "א", "א,", "מז)", "ייטב", "אלהים", "את", "שם", "שלמה", "משמך", "ויגדל", "[את]", "כסאו", "מכסאך", "אורח", "ארעא", "למימרא", "ליה", "למלכא", "הכי", "א\"ל", "מעין", "קאמרה", "ליה"]
def evidencemodel (p : Person) : Bool :=
  if p = «rava» then decide ((source105b13.drop 1).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((source105b13.drop 2).take 3 = ["לרבה", "בר", "מרי"]) else
  false

def evidenceinfer (p : Person) : Bool :=
  if p = «rava» then decide ((source105b13.drop 1).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((source105b13.drop 2).take 3 = ["לרבה", "בר", "מרי"]) else
  false

def evidencetransfer (p : Person) : Bool :=
  if p = «rava» then decide ((source105b13.drop 1).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((source105b13.drop 2).take 3 = ["לרבה", "בר", "מרי"]) else
  false

def source105b14 : List String := ["דאי", "לא", "תימא", "הכי", "(שופטים", "ה,", "כד)", "תבורך", "מנשים", "יעל", "אשת", "חבר", "הקיני", "מנשים", "באהל", "תבורך", "נשים", "באהל", "מאן", "נינהו", "שרה", "רבקה", "רחל", "ולאה", "אורח", "ארעא", "למימר", "הכי", "אלא", "מעין", "קאמר", "הכא", "נמי", "מעין", "קאמר"]
def evidencetwoRoles (p : Person) : Bool :=
  if p = «heber-the-kenite» then decide ((source105b14.drop 11).take 2 = ["חבר", "הקיני"]) else
  false

theorem model (p : Person) : (evidencemodel «rava» = true ∧ evidencemodel «rabbah-b-mari» = true) ∧
    (parallelPassage «yael» p ↔ p ∈ [«sarah»,«rebecca»,«rachel»,«leah»]) := by
  refine ⟨by decide, ?_⟩
  simp [parallelPassage,TentBlessing.compared,show «yael» ≠ «king-solomon» by decide]
theorem infer (r : Person → Person → Reading) (h : uniform r)
    (a : r «yael» «sarah» ≠ .above) : (evidenceinfer «rava» = true ∧ evidenceinfer «rabbah-b-mari» = true) ∧
    (r «king-solomon» «king-david» = .like) := by
  refine ⟨by decide, ?_⟩
  rw [h _ _ ((model _).2.mpr (by simp))] at a
  cases t : r «king-solomon» «king-david» <;> simp_all
theorem transfer (r : Person → Person → Reading) (h : uniform r)
    (a : r «king-solomon» «king-david» = .like) (p : Person) (b : TentBlessing.compared «yael» p) :
    (evidencetransfer «rava» = true ∧ evidencetransfer «rabbah-b-mari» = true) ∧
    (r «yael» p = .like) := by
  refine ⟨by decide, ?_⟩
  exact (h _ _ (.inr b)).trans a
def wife (p q : Person) := p = «yael» ∧ q = «heber-the-kenite»
theorem twoRoles (p : Person) (h : wife «yael» p) : (evidencetwoRoles «heber-the-kenite» = true) ∧
    (¬parallelPassage «yael» p) := by
  refine ⟨by decide, ?_⟩
  rw [h.2,(model _).2]
  decide

end Talmud.BlessingParallel
