import VerifiedTalmud.Catalog
/-! 159b:5–7. The count is halves of the grandfather’s estate reaching the son’s paternal brothers. If the grandfather died first the son inherited and passes it on; if the son died first he did not, unless a son inherits from his mother’s side in the grave. Were the son to inherit in the grave, the order of death would not matter and there would be nothing to divide; since the heirs divide, he does not. -/
namespace Talmud.InheritingFromTheMotherInTheGrave
open Catalog

def paragraph5 : List String := ["בעו", "מיניה", "מרב", "ששת", "בן", "מהו", "שיירש", "את", "אמו", "בקבר", "להנחיל", "לאחין", "מן", "האב", "אמר", "להו", "רב", "ששת", "תניתוה", "האב", "שנשבה", "ומת", "בנו", "במדינה", "ובן", "שנשבה", "ומת", "אביו", "במדינה", "יורשי", "האב", "ויורשי", "הבן", "יחלוקו"]
def paragraph6 : List String := ["היכי", "דמי", "אילימא", "כדקתני", "הי", "נינהו", "יורשי", "האב", "והי", "נינהו", "יורשי", "הבן", "אלא", "לאו", "הכי", "קאמר", "אב", "שנשבה", "ומת", "בן", "בתו", "במדינה", "ובן", "בתו", "שנשבה", "ומת", "אבי", "אמו", "במדינה", "ולא", "ידעינן", "הי", "מינייהו", "מית", "ברישא", "יורשי", "האב", "ויורשי", "הבן", "יחלוקו"]
def paragraph7 : List String := ["ואם", "איתא", "נהי", "נמי", "דבן", "מת", "ברישא", "לירתיה", "לאבוה", "דאמיה", "בקבריה", "ולירתינהו", "לאחוה", "מן", "אבוה", "אלא", "לאו", "שמע", "מינה", "אין", "הבן", "יורש", "את", "אמו", "בקבר", "להנחיל", "לאחין", "מאב"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev sonsHeirsHalves (inheritsInGrave sonFirst : Bool) : Nat := if !sonFirst || inheritsInGrave then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 16).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 29).take 5 = ["יורשי", "האב", "ויורשי", "הבן", "יחלוקו"]) ∧
    (sonsHeirsHalves false true = 0 ∧ sonsHeirsHalves false false = 2 ∧ sonsHeirsHalves true f = 2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 93).take 9 = ["אין", "הבן", "יורש", "את", "אמו", "בקבר", "להנחיל", "לאחין", "מאב"]) ∧
    (sonsHeirsHalves true true = sonsHeirsHalves true false ∧ sonsHeirsHalves false true ≠ sonsHeirsHalves false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InheritingFromTheMotherInTheGrave
