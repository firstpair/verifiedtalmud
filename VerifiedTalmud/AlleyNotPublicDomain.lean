import VerifiedTalmud.Catalog
/-! 85b:1–2. An alley. To both. -/
namespace Talmud.AlleyNotPublicDomain
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "ברה\"ר", "ממש", "לא", "סימטא", "והא", "דומיא", "דחצר", "שאינה", "של", "שניהם", "קתני"]
def paragraph2 : List String := ["מאי", "חצר", "שאינה", "של", "שניהם", "נמי", "דלא", "דהאי", "כולה", "ולא", "דהאי", "כולה", "אלא", "דתרוייהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev publicDomain3820 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["מאי", "לאו", "ברה\"ר", "ממש", "לא", "סימטא"]) ∧
    (publicDomain3820 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 8 = ["דלא", "דהאי", "כולה", "ולא", "דהאי", "כולה", "אלא", "דתרוייהו"]) ∧
    (publicDomain3820 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlleyNotPublicDomain
