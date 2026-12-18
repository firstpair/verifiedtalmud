import VerifiedTalmud.Catalog
/-! 128b:16–17. In Rabban Shimon ben Gamliel’s practice as explained by Abaye, fix the need for renewed care and consider either intervention. Use the passage’s premise about a nonkosher mother conditionally. Without rejection there is no need, and after rejection the text expects no return. -/
namespace Talmud.RestoringMaternalCareOnAFestival
open Catalog

def paragraph16 : List String := ["אמר", "רשב\"ג", "מרחמין", "היינו", "על", "בהמה", "טהורה", "ביו\"ט", "היכי", "עביד", "אמר", "אביי", "מביא", "בול", "של", "מלח", "ומניח", "לה", "בתוך", "הרחם", "כדי", "שתזכור", "צערה", "ותרחם", "עליו", "ומזלפין", "מי", "שליא", "על", "גבי", "ולד", "כדי", "שתריח", "ריחו", "ותרחם", "עליו", "ודוקא", "טהורה", "אבל", "טמאה", "לא"]
def paragraph17 : List String := ["מ\"ט", "טמאה", "לא", "מרחקא", "ולדא", "ואי", "מרחקא", "ולדא", "לא", "מקרבא:"]

def words : List String := paragraph16 ++ paragraph17
abbrev permitted1278 (kosher rejected : Bool) := kosher = true ∧ rejected = true
abbrev useful1278 (rejected returns : Bool) := rejected = true ∧ returns = true

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 1 = ["רשב\"ג"]) else
  if p = «abaye» then decide ((words.drop 11).take 1 = ["אביי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 6 = ["מרחמין", "היינו", "על", "בהמה", "טהורה", "ביו\"ט"] ∧
     (words.drop 36).take 5 = ["ודוקא", "טהורה", "אבל", "טמאה", "לא"]) ∧
    (permitted1278 k true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (r t : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 42).take 9 = ["טמאה", "לא", "מרחקא", "ולדא", "ואי", "מרחקא", "ולדא", "לא", "מקרבא:"]) ∧
    ((r = true → t = false) → ¬ useful1278 r t) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

end Talmud.RestoringMaternalCareOnAFestival
