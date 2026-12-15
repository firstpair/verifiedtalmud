import VerifiedTalmud.Catalog
/-! 71b:19. The first reading follows the later status. The correction restores the earlier category despite the passage of time. Require a real status change and a reading that changes the outcome with it. Losing the example does not settle the general claim. -/
namespace Talmud.YohanansEmendationAndTheChangeOfStatus
open Catalog

def words : List String := ["לימא", "מסייעא", "ליה", "סרחה", "ואחר", "כך", "בגרה", "תידון", "בחנק", "בסקילה", "מ\"ט", "לא", "לאו", "משום", "דהואיל", "ואישתני", "אישתני", "וכ\"ש", "הכא", "דאישתני", "לגמרי", "האמר", "ליה", "רבי", "יוחנן", "לתנא", "תני", "תידון", "בסקילה:"]

abbrev teacher := «rabbi-yochanan-b-napacha»
abbrev followsLater (emended : Bool) := !emended
abbrev supports (changed emended : Bool) := changed && followsLater emended

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 6 = ["סרחה", "ואחר", "כך", "בגרה", "תידון", "בחנק"] ∧
     (words.drop 21).take 8 = ["האמר", "ליה", "רבי", "יוחנן", "לתנא", "תני", "תידון", "בסקילה:"]) ∧
    (teacher = «rabbi-yochanan-b-napacha» ∧ supports true false = true ∧ supports true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["לאו", "משום", "דהואיל", "ואישתני", "אישתני"]) ∧
    (supports c e = true ↔ c = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.YohanansEmendationAndTheChangeOfStatus
