import VerifiedTalmud.Catalog
/-! 65b:5. A partial transfer and a conditional transfer of the whole. -/
namespace Talmud.ProportionalPurchase
open Catalog

def words : List String := ["עני", "רבא", "בתריה", "פעמים", "ששניהם", "מותרין", "דאמר", "ליה", "קני", "כשיעור", "זוזך", "פעמים", "ששניהם", "אסורין", "דא\"ל", "לכי", "מייתית", "קני", "מעכשיו"]

def benefit (p : Person) (proportional : Bool) := if p = «rava» then words[if proportional then 5 else 13]? else none
theorem comparison : benefit «rava» true = some "מותרין" ∧ benefit «rava» false = some "אסורין" ∧
    (words.drop 3).take 2 = (words.drop 11).take 2 := by decide
theorem shares (total paid : Nat) (h : 0 < paid) (k : paid < total) :
    paid + (total-paid) = total ∧ 0 < paid ∧ 0 < total-paid ∧ paid ≠ total ∧ benefit «rava» true = some "מותרין" := by
  exact ⟨by omega,h,by omega,by omega,by decide⟩

end Talmud.ProportionalPurchase
