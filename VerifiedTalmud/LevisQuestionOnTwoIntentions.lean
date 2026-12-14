import VerifiedTalmud.Catalog
/-! 30b:9. The first flag marks intent to eat the next day, the second intent to eat outside the permitted area. Levi asked about one olive-bulk with both intents. It is a mixture of intentions, so the offering is not piggul; intent for the next day alone would make it piggul. -/
namespace Talmud.LevisQuestionOnTwoIntentions
open Catalog

def words : List String := ["תא", "שמע", "דבעא", "מיניה", "לוי", "מרבי", "חישב", "לאכול", "כזית", "למחר", "בחוץ", "מהו", "א\"ל", "זו", "שאילה", "עירוב", "מחשבות", "הוי"]

abbrev mixed (tomorrow outside : Bool) : Bool := tomorrow && outside
abbrev piggulKaret (tomorrow outside : Bool) : Bool := tomorrow && !outside

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 4).take 1 = ["לוי"]) else
  if p = «rabi» then decide ((words.drop 5).take 1 = ["מרבי"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 5 = ["חישב", "לאכול", "כזית", "למחר", "בחוץ"]) ∧
    (mixed true true = true ∧ mixed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 5 = ["זו", "שאילה", "עירוב", "מחשבות", "הוי"]) ∧
    (piggulKaret true true = false ∧ piggulKaret true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevisQuestionOnTwoIntentions
