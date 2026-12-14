import VerifiedTalmud.Catalog
/-! 34b:2–3. The first flag marks a restriction of rabbinic rest and the second marks twilight. The case stands in a karmelit, where carrying is restricted only rabbinically. The model considers timing alone. -/
namespace Talmud.TwilightRabbinicRest
open Catalog

def paragraph2 : List String := ["דנתכוון", "לשבות", "היכא", "אי", "למעלה", "הוא", "במקום", "אחד", "ועירובו", "במקום", "אחר", "הוא", "אי", "למטה", "פשיטא", "הוא", "ועירובו", "במקום", "אחד"]
def paragraph3 : List String := ["לא", "צריכא", "דקאי", "בכרמלית", "ונתכוון", "לשבות", "למעלה", "ורבי", "היא", "דאמר", "כל", "דבר", "שהוא", "משום", "שבות", "לא", "גזרו", "עליו", "בין", "השמשות:"]

def words : List String := paragraph2 ++ paragraph3
abbrev decreed (shevut twilight : Bool) := !(shevut && twilight)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 26).take 2 = ["ורבי", "היא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 29).take 10 = ["כל", "דבר", "שהוא", "משום", "שבות", "לא", "גזרו", "עליו", "בין", "השמשות:"]) ∧
    (decreed s true = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 21).take 5 = ["דקאי", "בכרמלית", "ונתכוון", "לשבות", "למעלה"]) ∧
    (decreed true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwilightRabbinicRest
