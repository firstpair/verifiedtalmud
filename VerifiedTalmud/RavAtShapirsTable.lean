import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:18. Follow the aligned reading of Rav Shapir as the name of the host. The first occurrence of Rav refers to the visitor. Use three equal portions measured in common units and classify them by the three preparations in the account. -/
namespace Talmud.RavAtShapirsTable
open Catalog

def words : List String := ["רב", "איקלע", "לבי", "רב", "שפיר", "אייתו", "לקמייהו", "ההוא", "כוורא", "תילתא", "בישולא", "תילתא", "מילחא", "ותילתא", "טוויא"]

abbrev visit1230 := («rav»,«rav-shapir-moed-katan»)
abbrev portion1230 (cooked salted broiled : Nat) := cooked = salted ∧ salted = broiled

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["רב"]) else
  if p = «rav-shapir-moed-katan» then decide ((words.drop 3).take 2 = ["רב", "שפיר"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-shapir-moed-katan» = true ∧
     (words.drop 0).take 9 = ["רב", "איקלע", "לבי", "רב", "שפיר", "אייתו", "לקמייהו", "ההוא", "כוורא"]) ∧
    (visit1230.2 = «rav-shapir-moed-katan» ∧ visit1230.1 = «rav» ∧ visit1230.1 ≠ visit1230.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-shapir-moed-katan» = true ∧
     (words.drop 9).take 6 = ["תילתא", "בישולא", "תילתא", "מילחא", "ותילתא", "טוויא"]) ∧
    (portion1230 a b c → a + c = 2*b ∧ a+b+c = 3*b) := by
  refine ⟨by decide, ?_⟩
  unfold portion1230
  omega

end Talmud.RavAtShapirsTable
