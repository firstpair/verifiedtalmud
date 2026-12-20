import VerifiedTalmud.Catalog
/-! 62a:9. Rabbi Neḥemya and Rabbi Eliezer ben Ya’akov cite an available positive act. A signed but uncollected instrument distinguishes a possible act of cancellation from repayment, blocking the proposed inference about the first tanna. The reply treats fixing the terms as significant before actual collection. Compare cancellation of a signed instrument before payment with the return reading after payment. -/
namespace Talmud.TearingTheInstrumentAndRepayment
open Catalog

def words : List String := ["מכלל", "דתנא", "קמא", "סבר", "לאו", "בני", "אהדורי", "נינהו", "לא", "מאי", "קום", "עשה", "לקרוע", "שטרא"]
def context62ap8 : List String := ["תנאי", "היא", "דתניא", "רבי", "נחמיה", "ורבי", "אליעזר", "בן", "יעקב", "פוטרין", "את", "המלוה", "ואת", "הערב", "מפני", "שיש", "בהן", "קום", "עשה", "מאי", "קום", "עשה", "לאו", "משום", "דאמרינן", "להו", "קומו", "אהדורו"]
def context62ap11 : List String := ["לעולם", "קסבר", "שטר", "העומד", "לגבות", "לאו", "כגבוי", "דמי", "והא", "קא", "משמע", "לן", "דשומא", "מילתא", "היא"]


def remedy (returnReading collected documented : Bool) :=
  if returnReading then collected else documented && !collected

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((context62ap8.drop 3).take 2 = ["רבי", "נחמיה"]) else
  if p = «rabbi-eliezer-b-yaakov-(ii)» then decide ((context62ap8.drop 5).take 4 = ["ורבי", "אליעזר", "בן", "יעקב"]) else
  false

theorem alternative (signed : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-eliezer-b-yaakov-(ii)» = true ∧
     (context62ap8.drop 26).take 2 = ["קומו", "אהדורו"] ∧
     (words.drop 0).take 8 = ["מכלל", "דתנא", "קמא", "סבר", "לאו", "בני", "אהדורי", "נינהו"]) ∧
    (remedy false false signed = true ↔ signed = true ∧ remedy true false signed = false) := by
  refine ⟨by decide, ?_⟩
  cases signed <;> decide

theorem document (paid : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-eliezer-b-yaakov-(ii)» = true ∧
     (context62ap11.drop 2).take 6 = ["שטר", "העומד", "לגבות", "לאו", "כגבוי", "דמי"] ∧
     (context62ap11.drop 12).take 3 = ["דשומא", "מילתא", "היא"] ∧
     (words.drop 8).take 6 = ["לא", "מאי", "קום", "עשה", "לקרוע", "שטרא"]) ∧
    (remedy false paid true ≠ remedy true paid true ∧ (remedy false paid true = true ↔ paid = false)) := by
  refine ⟨by decide, ?_⟩
  cases paid <;> decide

end Talmud.TearingTheInstrumentAndRepayment
