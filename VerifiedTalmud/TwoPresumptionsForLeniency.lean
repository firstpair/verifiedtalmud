import VerifiedTalmud.Catalog
/-! 36a:1–2. Rava says that in the case of impurity there are two presumptions favoring leniency, and in the eruv case only one; two presumptions suffice to rule leniently. The Gemara notes that two rulings of Rabbi Yosei (the Tanna Rabbi Yose ben Ḥalafta) also seem to contradict each other; Rava’s count of presumptions applies to them too. -/
namespace Talmud.TwoPresumptionsForLeniency
open Catalog

def paragraph1 : List String := ["רבא", "אמר", "התם", "תרי", "חזקי", "לקולא", "והכא", "חדא", "חזקה", "לקולא"]
def paragraph2 : List String := ["קשיא", "דר'", "יוסי", "אדר'", "יוסי"]

def words : List String := paragraph1 ++ paragraph2
abbrev lenient (presumptions : Nat) : Bool := presumptions ≥ 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 10 = ["רבא", "אמר", "התם", "תרי", "חזקי", "לקולא", "והכא", "חדא", "חזקה", "לקולא"]) ∧
    (lenient 2 = true ∧ lenient 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 5 = ["קשיא", "דר'", "יוסי", "אדר'", "יוסי"]) ∧
    (lenient 3 = true ∧ lenient 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPresumptionsForLeniency
