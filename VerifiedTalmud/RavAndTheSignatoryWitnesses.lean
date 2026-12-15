import VerifiedTalmud.Catalog
/-! 94a:14. On Rabbi Meir’s view the signatory witnesses effect the transaction; the first two flags mark signatory and delivery witnesses, the third selects Rabbi Meir’s view. Rabbi Meir is written as the abbreviation ר״מ and is not named in Lean. Rav’s ruling about the two deeds; anyone the model marks as the proposed author is Rav. -/
namespace Talmud.RavAndTheSignatoryWitnesses
open Catalog

def words : List String := ["לימא", "רב", "דאמר", "כר\"מ", "דאמר", "עדי", "חתימה", "כרתי"]

abbrev effective (signatories deliveryWitnesses meirView : Bool) : Bool := if meirView then signatories else deliveryWitnesses
abbrev proposed (p : Person) : Bool := decide (p = «rav»)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["לימא", "רב"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 3 = ["עדי", "חתימה", "כרתי"]) ∧
    (effective true false true = true ∧ effective false d true = false ∧ effective s true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["לימא", "רב", "דאמר"]) ∧
    (∀ p : Person, proposed p = true → p = «rav») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavAndTheSignatoryWitnesses
