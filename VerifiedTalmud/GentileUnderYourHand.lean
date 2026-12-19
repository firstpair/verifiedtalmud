import VerifiedTalmud.Catalog
/-! 16a:1. Under your control. Nothing possible. -/
namespace Talmud.GentileUnderYourHand
open Catalog

def words : List String := ["בעובד", "כוכבים", "שישנו", "תחת", "ידך", "או", "אינו", "אלא", "בעובד", "כוכבים", "שאינו", "תחת", "ידך", "אמרת", "וכי", "מה", "אפשר", "לעשות", "לו", "הא", "אין", "הכתוב", "מדבר", "אלא", "בעובד", "כוכבים", "שישנו", "תחת", "ידך:"]

abbrev underHand4206 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["בעובד", "כוכבים", "שישנו", "תחת", "ידך"]) ∧
    (underHand4206 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["וכי", "מה", "אפשר", "לעשות", "לו"]) ∧
    (underHand4206 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileUnderYourHand
