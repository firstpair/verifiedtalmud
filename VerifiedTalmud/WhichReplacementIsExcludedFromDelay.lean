import VerifiedTalmud.Catalog
/-! 5b:6–7. Ordinary replacements for burnt and peace offerings are themselves offered. The replacement sin offering goes to death. Neither supplies the exceptional case sought. The Gemara next tests a thanksgiving replacement. This necessary condition does not resolve the later objections. -/
namespace Talmud.WhichReplacementIsExcludedFromDelay
open Catalog

def paragraph6 : List String := ["אמר", "מר", "לא", "תאחר", "לשלמו", "הוא", "ולא", "חילופיו", "חילופי", "מאי", "אי", "חילופי", "עולה", "ושלמים", "מקרב", "קרבי"]
def paragraph7 : List String := ["אי", "חילופי", "חטאת", "למיתה", "אזלא", "אלא", "מאי", "חילופיו", "חילופי", "תודה"]

def words : List String := paragraph6 ++ paragraph7
abbrev possible305 (offered dies : Bool) := !offered && !dies

theorem textualCase  :
    ((words.drop 2).take 6 = ["לא", "תאחר", "לשלמו", "הוא", "ולא", "חילופיו"] ∧
     (words.drop 10).take 6 = ["אי", "חילופי", "עולה", "ושלמים", "מקרב", "קרבי"] ∧
     (words.drop 16).take 5 = ["אי", "חילופי", "חטאת", "למיתה", "אזלא"]) ∧
    (possible305 true false = false ∧ possible305 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o d : Bool) :
    ((words.drop 21).take 5 = ["אלא", "מאי", "חילופיו", "חילופי", "תודה"]) ∧
    (possible305 o d = true ↔ o = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

end Talmud.WhichReplacementIsExcludedFromDelay
