import VerifiedTalmud.Catalog
/-! 25a:12. Record the two directed claims in this proposed answer. No general statement about agreement elsewhere is intended. Any such relation would transfer the positive claim to the expressly denied direction. -/
namespace Talmud.AsymmetricAgreementInBekhorot
open Catalog

def words : List String := ["איבעית", "אימא", "רב", "סבר", "לה", "כר'", "יוסי", "בן", "המשולם", "ור'", "יוסי", "בן", "המשולם", "לא", "סבר", "לה", "כרב:"]

abbrev accepts (speaker source : Person) := speaker = «rav» ∧ source = «rabbi-yose-b-hameshullam»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["אימא", "רב"]) else
  if p = «rabbi-yose-b-hameshullam» then decide ((words.drop 5).take 4 = ["כר'", "יוסי", "בן", "המשולם"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 2).take 7 = ["רב", "סבר", "לה", "כר'", "יוסי", "בן", "המשולם"] ∧
     (words.drop 13).take 4 = ["לא", "סבר", "לה", "כרב:"]) ∧
    (accepts «rav» «rabbi-yose-b-hameshullam» ∧ ¬ accepts «rabbi-yose-b-hameshullam» «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Person → Person → Prop) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 0).take 2 = ["איבעית", "אימא"] ∧
     (words.drop 13).take 4 = ["לא", "סבר", "לה", "כרב:"]) ∧
    (r «rav» «rabbi-yose-b-hameshullam» → ¬ r «rabbi-yose-b-hameshullam» «rav» → ¬ (∀ x y, r x y → r y x)) := by
  refine ⟨by decide, ?_⟩
  intro h n sym; exact n (sym _ _ h)

end Talmud.AsymmetricAgreementInBekhorot
