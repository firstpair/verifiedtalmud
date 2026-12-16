import VerifiedTalmud.Catalog
/-! 23b:6–7. The pair records liability of the instigator and owner respectively. The first suggestion exempts only the former. The first answer allows a reading that exempts both. The instigator’s position is constant across the readings while the owner’s changes. -/
namespace Talmud.TwoReadingsOfTheExemptionInBavaKamma
open Catalog

def paragraph6 : List String := ["ת\"ש", "שיסה", "בו", "את", "הכלב", "שיסה", "בו", "את", "הנחש", "פטור", "מאן", "פטור", "משסה", "פטור", "וחייב", "בעל", "כלב", "ואי", "אמרת", "כחצר", "המזיק", "דמי", "לימא", "ליה", "מאי", "בעי", "ידך", "בפומיה", "דכלבאי"]
def paragraph7 : List String := ["אימא", "פטור", "אף", "משסה", "ואיבעית", "אימא", "דאפקיה", "לניביה", "וסרטיה"]

def words : List String := paragraph6 ++ paragraph7
abbrev parties117 (bothExempt : Bool) := (false,!bothExempt)

theorem textualCase  :
    ((words.drop 10).take 7 = ["מאן", "פטור", "משסה", "פטור", "וחייב", "בעל", "כלב"]) ∧
    (parties117 false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 29).take 4 = ["אימא", "פטור", "אף", "משסה"]) ∧
    ((parties117 r).1 = false ∧ (parties117 r).2 ≠ (parties117 (!r)).2) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoReadingsOfTheExemptionInBavaKamma
