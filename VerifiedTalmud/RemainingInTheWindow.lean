import VerifiedTalmud.Catalog
/-! 20b:1–3. Dirt eliminates ordinary use in the discussion. A hole also defeats the suggested secondary use. The scroll is no longer readable, but its need for storage still matters. The answer designates this very place for storage. -/
namespace Talmud.RemainingInTheWindow
open Catalog

def paragraph1 : List String := ["דלית", "בה", "שיעורא", "כדתנן", "חרס", "כדי", "ליתן", "בין", "פצים", "לחבירו"]
def paragraph2 : List String := ["כלי", "חרס", "חזי", "ליה", "דמיטנף", "חזי", "לאומנא", "דמנקב"]
def paragraph3 : List String := ["ספר", "תורה", "חזי", "למקרא", "בבלוי", "והא", "בעי", "גניזה", "שם", "תהא", "גניזתה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev vesselUse (dirty pierced : Bool) := !dirty || !pierced
abbrev scrollStays (worn storedHere : Bool) := worn && storedHere

theorem textualCase (d p : Bool) :
    ((words.drop 10).take 8 = ["כלי", "חרס", "חזי", "ליה", "דמיטנף", "חזי", "לאומנא", "דמנקב"]) ∧
    (vesselUse d p = false ↔ d = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

theorem consequence (w : Bool) :
    ((words.drop 18).take 5 = ["ספר", "תורה", "חזי", "למקרא", "בבלוי"] ∧
     (words.drop 23).take 6 = ["והא", "בעי", "גניזה", "שם", "תהא", "גניזתה"]) ∧
    (scrollStays w true ≠ scrollStays w false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RemainingInTheWindow
