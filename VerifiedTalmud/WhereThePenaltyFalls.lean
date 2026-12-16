import VerifiedTalmud.Catalog
/-! 45a:4. The aligned reply identifies Rav Yosef. The enslaved person is with the purchaser after the prohibited sale abroad. The fields mark purchaser and seller respectively. Model one current holder. The objection that both contributed to the transaction does not make both current holders. -/
namespace Talmud.WhereThePenaltyFalls
open Catalog

def words : List String := ["מסתברא", "היכא", "דאיכא", "איסורא", "התם", "קנסינן:"]

abbrev penalty610 (withBuyer : Bool) := (withBuyer,!withBuyer)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 1 = ["מסתברא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 5 = ["היכא", "דאיכא", "איסורא", "התם", "קנסינן:"]) ∧
    (penalty610 true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 6 = ["מסתברא", "היכא", "דאיכא", "איסורא", "התם", "קנסינן:"]) ∧
    ((penalty610 b).1 ≠ (penalty610 b).2) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WhereThePenaltyFalls
