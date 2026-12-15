import VerifiedTalmud.Catalog
/-! 34a:17. The text allows a gentile to nullify the status of the ashera. The flags indicate consecrated property and an actor qualified for this nullification. This baraita says no and states that its ash remains prohibited. The model tests this proposed route of nullification alone. -/
namespace Talmud.AshOfConsecratedPropertyAndNullification
open Catalog

def words : List String := ["ומיערב", "הוא", "דלא", "קעריב", "להו", "ותני", "להו", "משום", "דאשירה", "יש", "לה", "בטילה", "בעובד", "כוכבים", "הקדש", "אין", "לו", "בטילה", "עולמית", "קתני", "מיהא", "אפר", "הקדש", "לעולם", "אסור"]

abbrev canNullify (consecrated qualifiedActor : Bool) := !consecrated && qualifiedActor

theorem textualCase  :
    ((words.drop 8).take 6 = ["דאשירה", "יש", "לה", "בטילה", "בעובד", "כוכבים"]) ∧
    (canNullify false true = true ∧ canNullify false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (q : Bool) :
    ((words.drop 14).take 5 = ["הקדש", "אין", "לו", "בטילה", "עולמית"] ∧
     (words.drop 21).take 4 = ["אפר", "הקדש", "לעולם", "אסור"]) ∧
    (canNullify true q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.AshOfConsecratedPropertyAndNullification
