import VerifiedTalmud.Catalog
/-! 79b:13. The question addresses Rav and the first report of Rav Kahana. Rav’s reply counts women on the first occasion. A pure majority among them breaks the tie. In Rav’s proposed reconciliation the remaining men are evenly divided. Neither group forms a strict minority. -/
namespace Talmud.TwoPassoversAndChangingDenominators
open Catalog

def words : List String := ["לרב", "וללישנא", "קמא", "דרב", "כהנא", "הא", "דתניא", "טהורין", "עושין", "את", "הראשון", "וטמאין", "אין", "עושין", "לא", "את", "הראשון", "ולא", "את", "השני", "היכי", "מתרצי", "לה"]

abbrev majority139 (pureMen impureMen pureWomen impureWomen : Nat) := impureMen + impureWomen < pureMen + pureWomen

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["לרב"]) else
  false

theorem textualCase (i p n : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["טהורין", "עושין", "את", "הראשון"]) ∧
    (i < p → majority139 n n p i) := by
  refine ⟨by decide, ?_⟩
  unfold majority139
  omega

theorem consequence (n : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 11).take 9 = ["וטמאין", "אין", "עושין", "לא", "את", "הראשון", "ולא", "את", "השני"]) ∧
    (¬ majority139 n n 0 0 ∧ ¬ (n < n)) := by
  refine ⟨by decide, ?_⟩
  unfold majority139
  omega

end Talmud.TwoPassoversAndChangingDenominators
