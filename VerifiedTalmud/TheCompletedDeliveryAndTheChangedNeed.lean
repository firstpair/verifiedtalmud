import VerifiedTalmud.Catalog
/-! 116b:1–2. Restrict the comparison to death or recovery before arrival. Use an optional amount to leave other cases undecided. Test whether the full-wage precedent applies. Leave any partial remuneration outside the model. -/
namespace Talmud.TheCompletedDeliveryAndTheChangedNeed
open Catalog

def paragraph1 : List String := ["להביא", "כרוב", "ודורמסקנין", "לחולה", "והלך", "ומצאו", "שמת", "או", "שהבריא", "נותן", "לו", "שכרו", "משלם"]
def paragraph2 : List String := ["א\"ל", "מי", "דמי", "התם", "עביד", "שליח", "שליחותיה", "הכא", "לא", "עביד", "שליח", "שליחותיה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev fullPay (completed died recovered : Bool) := completed && (died || recovered)
abbrev earned (wage : Nat) (completed died recovered : Bool) : Option Nat := if fullPay completed died recovered then some wage else none

theorem textualCase (w : Nat) :
    ((words.drop 4).take 9 = ["והלך", "ומצאו", "שמת", "או", "שהבריא", "נותן", "לו", "שכרו", "משלם"]) ∧
    (earned w true true false = some w ∧ earned w true false true = some w) := by
  refine ⟨by decide, ?_⟩
  simp [earned, fullPay]

theorem consequence (d r : Bool) :
    ((words.drop 16).take 9 = ["התם", "עביד", "שליח", "שליחותיה", "הכא", "לא", "עביד", "שליח", "שליחותיה:"]) ∧
    (fullPay false d r = false ∧ fullPay true d (!d) = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.TheCompletedDeliveryAndTheChangedNeed
