import VerifiedTalmud.Catalog
/-! 60a:4–5. If his fanning would have sufficed to fan it he is liable; if not he is exempt. The flags mark sufficient fanning and the wind’s help. One who winnows on Shabbat and the wind helps him is liable however much the wind does; why then is the insufficient fanner exempt? -/
namespace Talmud.FanningTheFlameAndTheWind
open Catalog

def paragraph4 : List String := ["לבתה", "הרוח", "כולן", "פטורין:", "ת\"ר", "ליבה", "ולבתה", "הרוח", "אם", "יש", "בלבויו", "כדי", "ללבותה", "חייב", "ואם", "לאו", "פטור"]
def paragraph5 : List String := ["אמאי", "ליהוי", "כזורה", "ורוח", "מסייעתו"]

def words : List String := paragraph4 ++ paragraph5
abbrev liable (enough windAlso : Bool) : Bool := enough
abbrev liableShabbat (winnows windHelps : Bool) : Bool := winnows

theorem textualCase  :
    ((words.drop 8).take 9 = ["אם", "יש", "בלבויו", "כדי", "ללבותה", "חייב", "ואם", "לאו", "פטור"]) ∧
    (liable true true = true ∧ liable false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 18).take 4 = ["ליהוי", "כזורה", "ורוח", "מסייעתו"]) ∧
    (liableShabbat true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FanningTheFlameAndTheWind
