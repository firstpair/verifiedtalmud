import VerifiedTalmud.Catalog
/-! 53a:4. Within the pit Shmuel includes both causes. Fix the other conditions of the discussion. Compare the two impact cases only. The exemption is explained by the location outside the pit. -/
namespace Talmud.ShmuelsDistinctionBetweenImpactAndLocation
open Catalog

def words : List String := ["שמואל", "לטעמיה", "דאמר", "להבלו", "וכל", "שכן", "לחבטו", "אלא", "היכי", "דמי", "לאחריו", "מקול", "הכרייה", "דפטור", "כגון", "דנתקל", "בבור", "ונפל", "לאחורי", "הבור", "חוץ", "לבור"]

inductive Cause where | fumes | impact deriving DecidableEq
abbrev covered (inside : Bool) (_cause : Cause) := inside

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 4 = ["להבלו", "וכל", "שכן", "לחבטו"]) ∧
    (covered true .fumes = true ∧ covered true .impact = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 4 = ["לאחריו", "מקול", "הכרייה", "דפטור"] ∧
     (words.drop 17).take 5 = ["ונפל", "לאחורי", "הבור", "חוץ", "לבור"]) ∧
    (covered i .impact = false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ShmuelsDistinctionBetweenImpactAndLocation
