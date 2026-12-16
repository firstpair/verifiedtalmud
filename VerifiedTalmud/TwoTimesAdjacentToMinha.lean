import VerifiedTalmud.Catalog
/-! 107a:13–14. Count seasonal half hours from dawn. Take adjacent as half an hour before either prayer time, giving noon and the end of hour nine. The earlier possibility guards against a meal extending into the time needed for the offering, as completed on 107b. Compare the two hypotheses without deciding between them. -/
namespace Talmud.TwoTimesAdjacentToMinha
open Catalog

def paragraph13 : List String := ["סמוך", "למנחה:", "איבעיא", "להו", "סמוך", "למנחה", "גדולה", "תנן", "או", "דילמא", "סמוך", "למנחה", "קטנה", "תנן"]
def paragraph14 : List String := ["סמוך", "למנחה", "גדולה", "תנן", "ומשום", "פסח", "דילמא", "אתי", "למימשך"]

def words : List String := paragraph13 ++ paragraph14
abbrev cutoff208 (early : Bool) : Nat := if early then 12 else 18
abbrev restricted208 (early : Bool) (t : Nat) := cutoff208 early ≤ t

theorem textualCase  :
    ((words.drop 4).take 4 = ["סמוך", "למנחה", "גדולה", "תנן"] ∧
     (words.drop 10).take 4 = ["סמוך", "למנחה", "קטנה", "תנן"]) ∧
    (cutoff208 false - cutoff208 true = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Nat) :
    ((words.drop 18).take 5 = ["ומשום", "פסח", "דילמא", "אתי", "למימשך"]) ∧
    ((restricted208 true t ∧ ¬ restricted208 false t) ↔ 12 ≤ t ∧ t < 18) := by
  refine ⟨by decide, ?_⟩
  simp [restricted208, cutoff208]

end Talmud.TwoTimesAdjacentToMinha
