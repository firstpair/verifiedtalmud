import VerifiedTalmud.Catalog
/-! 33b:10–11. The owner’s grant of the double payment to the paying bailee might be explained by the extra work of caring for an animal. On this hypothesis utensils would be excluded. The converse argument at 33b:12 invokes higher possible payments on sale or slaughter. With just these two proposed restrictions, admitting both examples rules both out. -/
namespace Talmud.DoublePaymentForTwoDeposits
open Catalog

def paragraph10 : List String := ["גמ׳", "למה", "ליה", "למתני", "בהמה", "ולמה", "ליה", "למתני", "כלים"]
def paragraph11 : List String := ["צריכי", "דאי", "תנא", "בהמה", "הוה", "אמינא", "בהמה", "הוא", "דמקני", "ליה", "כפילא", "משום", "דנפיש", "טירחה", "לעיולה", "ולאפוקה", "אבל", "כלים", "דלא", "נפיש", "טירחייהו", "אימא", "לא", "מקני", "ליה", "כפילא"]

def words : List String := paragraph10 ++ paragraph11
def context33bp12 : List String := ["ואי", "תנא", "כלים", "הוה", "אמינא", "כלים", "הוא", "דקמקני", "ליה", "כפילא", "משום", "דלא", "נפיש", "כפלייהו", "אבל", "בהמה", "דכי", "טבח", "ומכר", "משלם", "תשלומי", "ד'", "וה'", "אימא", "לא", "מקני", "ליה", "כפילא", "צריכא"]
def transfer (requireEffort limitExposure animal : Bool) :=
  (!requireEffort || animal) && (!limitExposure || !animal)

theorem textualCase (animal : Bool) :
    ((words.drop 1).take 8 = ["למה", "ליה", "למתני", "בהמה", "ולמה", "ליה", "למתני", "כלים"] ∧
     (words.drop 20).take 5 = ["משום", "דנפיש", "טירחה", "לעיולה", "ולאפוקה"] ∧
     (words.drop 25).take 5 = ["אבל", "כלים", "דלא", "נפיש", "טירחייהו"]) ∧
    ((context33bp12.drop 14).take 15 = ["אבל", "בהמה", "דכי", "טבח", "ומכר", "משלם", "תשלומי", "ד'", "וה'", "אימא", "לא", "מקני", "ליה", "כפילא", "צריכא"] ∧ (transfer true false animal = true ↔ animal = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases animal <;> decide

theorem consequence (effort cap : Bool) :
    ((words.drop 30).take 5 = ["אימא", "לא", "מקני", "ליה", "כפילא"]) ∧
    ((context33bp12.drop 14).take 15 = ["אבל", "בהמה", "דכי", "טבח", "ומכר", "משלם", "תשלומי", "ד'", "וה'", "אימא", "לא", "מקני", "ליה", "כפילא", "צריכא"] ∧ ((transfer effort cap false = true ∧ transfer effort cap true = true) ↔ effort = false ∧ cap = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases effort <;> cases cap <;> decide

end Talmud.DoublePaymentForTwoDeposits
