import VerifiedTalmud.Catalog
/-! 113a:8. Use the numeral in the source without converting monetary units. Fix the marriage case in the opening clause. In this case the passage infers absence of a default obligation. Vary the face amount of the proposed contract. -/
namespace Talmud.AContractUndertakenVoluntarily
open Catalog

def words : List String := ["ופקח", "שנשא", "חרשת", "או", "שוטה", "אפי'", "כתב", "לה", "מאה", "מנה", "כתובתה", "קיימת", "מפני", "שרצה", "לזוק", "בנכסיו", "טעמא", "דרצה", "הא", "לא", "רצה", "אין", "לה", "דא\"כ", "מימנעי", "ולא", "נסבי", "לה"]

abbrev obligation (undertaken : Bool) (amount : Nat) := if undertaken then amount else 0

theorem textualCase  :
    ((words.drop 5).take 7 = ["אפי'", "כתב", "לה", "מאה", "מנה", "כתובתה", "קיימת"]) ∧
    (obligation true 100 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 16).take 7 = ["טעמא", "דרצה", "הא", "לא", "רצה", "אין", "לה"]) ∧
    (obligation true n ≠ obligation false n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [obligation]; omega

end Talmud.AContractUndertakenVoluntarily
