import VerifiedTalmud.Catalog
/-! 51a:9. The second flag selects Rabbi Yehuda’s view. Under the first view both have a claim for overcharging. Only the merchant is excluded. -/
namespace Talmud.MerchantOverchargeClaim
open Catalog

def words : List String := ["מתני׳", "אחד", "הלוקח", "ואחד", "המוכר", "יש", "להן", "אונאה", "כשם", "שאונאה", "להדיוט", "כך", "אונאה", "לתגר", "ורבי", "יהודה", "אומר", "אין", "אונאה", "לתגר", "מי", "שהוטל", "עליו", "ידו", "על", "העליונה", "רצה", "אומר", "לו", "תן", "לי", "מעותי", "או", "תן", "לי", "מה", "שאניתני:"]

abbrev hasClaim (merchant yehudaView : Bool) := !(merchant && yehudaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 1 = ["יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 6 = ["כשם", "שאונאה", "להדיוט", "כך", "אונאה", "לתגר"]) ∧
    (hasClaim m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 3 = ["אין", "אונאה", "לתגר"]) ∧
    (hasClaim m true = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MerchantOverchargeClaim
