import VerifiedTalmud.Catalog
/-! 36b:1–2. Yes. Trusted. -/
namespace Talmud.ToEvadeOrSupport
open Catalog

def paragraph1 : List String := ["דאית", "ליה", "לאשתמוטי"]
def paragraph2 : List String := ["סיפא", "ודאי", "מסייעא", "ליה", "מאיש", "פלוני", "הרי", "זה", "נאמן"]

def words : List String := paragraph1 ++ paragraph2
abbrev trusted3684 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["דאית", "ליה", "לאשתמוטי"]) ∧
    (trusted3684 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["מאיש", "פלוני", "הרי", "זה", "נאמן"]) ∧
    (trusted3684 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToEvadeOrSupport
