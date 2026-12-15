import VerifiedTalmud.Catalog
/-! 8a:11. Use the inclusive interval in this passage. Earlier festivities are outside the predicate. Restrict to the two periods discussed here within any otherwise applicable limit on wedding celebrations. -/
namespace Talmud.WeddingInvitationAfterThirtyDays
open Catalog

def words : List String := ["משבעה", "ועד", "שלשים", "בין", "אמר", "להו", "מחמת", "הלולא", "ובין", "לא", "אמר", "להו", "מחמת", "הלולא", "מברך", "שהשמחה", "במעונו", "מכאן", "ואילך", "אי", "אמר", "להו", "מחמת", "הלולא", "מברך", "שהשמחה", "במעונו", "ואי", "לא", "לא"]

abbrev joyFormula (day : Nat) (announced : Bool) := 7 ≤ day ∧ (day ≤ 30 ∨ announced = true)

theorem textualCase (n : Nat) :
    ((words.drop 0).take 17 = ["משבעה", "ועד", "שלשים", "בין", "אמר", "להו", "מחמת", "הלולא", "ובין", "לא", "אמר", "להו", "מחמת", "הלולא", "מברך", "שהשמחה", "במעונו"]) ∧
    (joyFormula n false ↔ 7 ≤ n ∧ n ≤ 30) := by
  refine ⟨by decide, ?_⟩
  simp [joyFormula]

theorem consequence (n : Nat) :
    ((words.drop 17).take 13 = ["מכאן", "ואילך", "אי", "אמר", "להו", "מחמת", "הלולא", "מברך", "שהשמחה", "במעונו", "ואי", "לא", "לא"]) ∧
    (joyFormula n true ∧ ¬ joyFormula n false ↔ 31 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [joyFormula] <;> omega

end Talmud.WeddingInvitationAfterThirtyDays
