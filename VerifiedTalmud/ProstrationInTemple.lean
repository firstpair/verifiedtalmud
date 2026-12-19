import VerifiedTalmud.Catalog
/-! 14b:1–3. The flag says whether the long way. Exempt. -/
namespace Talmud.ProstrationInTemple
open Catalog

def paragraph1 : List String := ["הפנימית", "נאכלת", "והחיצונה", "נשרפת", "וכל", "שלא", "נעשית", "בכל", "אלו", "הנכנס", "לשם", "אין", "חייב", "עליה:"]
def paragraph2 : List String := ["נטמא", "בעזרה", "ונעלמה", "ממנו", "טומאה", "וזכור", "את", "המקדש", "נעלם", "הימנו", "מקדש", "וזכור", "הטומאה", "נעלם", "ממנו", "זה", "וזה", "והשתחוה", "או", "ששהה", "בכדי", "השתחואה", "או", "בא", "לו", "בארוכה", "חייב", "בקצרה", "פטור"]
def paragraph3 : List String := ["זו", "היא", "מצות", "עשה", "שבמקדש", "שאין", "חייבין", "עליה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev liable5320 (long : Bool) : Bool := long

theorem textualCase  :
    ((words.drop 37).take 4 = ["בא", "לו", "בארוכה", "חייב"]) ∧
    (liable5320 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 2 = ["בקצרה", "פטור"]) ∧
    (liable5320 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProstrationInTemple
