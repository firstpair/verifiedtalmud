import VerifiedTalmud.Catalog
/-! 140b:19. In the Mishnah’s case the sieve may carry straw to the trough. The comparison distinguishes this from separating material. His blanket restriction rules out even the permitted use in the Mishnah. The name here does not distinguish the two catalog namesakes. -/
namespace Talmud.TheSieveAndTheVetches
open Catalog

def words : List String := ["אין", "שולין", "את", "הכרשינין:", "מתני'", "דלא", "כי", "האי", "תנא", "דתניא", "ר\"א", "בן", "יעקב", "אומר", "אין", "משגיחין", "בכברה", "כל", "עיקר:"]

abbrev permitted122 (strict merelyCarrying : Bool) := !strict && merelyCarrying

theorem textualCase (c : Bool) :
    ((words.drop 0).take 4 = ["אין", "שולין", "את", "הכרשינין:"] ∧
     (words.drop 4).take 5 = ["מתני'", "דלא", "כי", "האי", "תנא"]) ∧
    (permitted122 false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 10).take 9 = ["ר\"א", "בן", "יעקב", "אומר", "אין", "משגיחין", "בכברה", "כל", "עיקר:"]) ∧
    (permitted122 false true ≠ permitted122 true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSieveAndTheVetches
