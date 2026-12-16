import VerifiedTalmud.Catalog
/-! 81b:3. Compare two proposed tests in the transaction with the grocer or baker. Assume pulling would suffice in either test. The preceding mishnah supplies payment while the question denies pulling. In this comparison the purchase then depends precisely on allowing payment to suffice. -/
namespace Talmud.PaymentWithoutPullingInTheEiruvQuestion
open Catalog

def words : List String := ["גמ׳", "מ\"ט", "דר'", "אליעזר", "הא", "לא", "משך"]

abbrev acquired167 (paid pulled moneyWorks : Bool) := pulled || (paid && moneyWorks)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 1 = ["אליעזר"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 6 = ["מ\"ט", "דר'", "אליעזר", "הא", "לא", "משך"]) ∧
    (acquired167 p t true ≠ acquired167 p t false ↔ p = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 3 = ["הא", "לא", "משך"]) ∧
    (acquired167 true false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PaymentWithoutPullingInTheEiruvQuestion
