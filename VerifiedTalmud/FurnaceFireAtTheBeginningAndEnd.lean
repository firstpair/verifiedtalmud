import VerifiedTalmud.Catalog
/-! 53a:14–16. The first flag says the fire is as thick as a furnace opening, the second that its light is used. A fire that thick is also kindled for light. At the beginning the fire only heats and no blessing is said; at the end its light is used and the blessing is said. -/
namespace Talmud.FurnaceFireAtTheBeginningAndEnd
open Catalog

def paragraph14 : List String := ["ת\"ר", "היה", "מהלך", "חוץ", "לכרך", "וראה", "אור", "אם", "עבה", "כפי", "הכבשן", "מברך", "עליו", "ואם", "לאו", "אינו", "מברך", "עליו"]
def paragraph15 : List String := ["תני", "חדא", "אור", "של", "כבשן", "מברכין", "עליו", "ותניא", "אידך", "אין", "מברכין", "עליו"]
def paragraph16 : List String := ["לא", "קשיא", "הא", "בתחלה", "הא", "לבסוף"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev blessOverFire (furnaceThick usedForLight : Bool) : Bool := furnaceThick && usedForLight

theorem textualCase  :
    ((words.drop 7).take 11 = ["אם", "עבה", "כפי", "הכבשן", "מברך", "עליו", "ואם", "לאו", "אינו", "מברך", "עליו"]) ∧
    (blessOverFire true true = true ∧ blessOverFire false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 30).take 6 = ["לא", "קשיא", "הא", "בתחלה", "הא", "לבסוף"]) ∧
    (blessOverFire true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FurnaceFireAtTheBeginningAndEnd
