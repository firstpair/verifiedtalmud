import VerifiedTalmud.Catalog
/-! 37a:5. Treat the visible bands and inner binding as independently observable. The reply proposes a case containing both. A display alone cannot settle whether a qualifying inner binding exists. A counterexample would additionally require its absence. -/
namespace Talmud.MeirGoldenBands
open Catalog

def words : List String := ["ר'", "מאיר", "אומר", "אפילו", "במשיחה", "כו':", "תניא", "א\"ר", "מאיר", "מעשה", "ביקירי", "ירושלים", "שהיו", "אוגדין", "את", "לולביהן", "בגימוניות", "של", "זהב", "אמרו", "לו", "משם", "ראיה", "במינו", "היו", "אוגדין", "אותו", "מלמטה"]

abbrev compatible (gold inner : Bool) := gold = true ∧ inner = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["מאיר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 3 = ["בגימוניות", "של", "זהב"] ∧
     (words.drop 23).take 5 = ["במינו", "היו", "אוגדין", "אותו", "מלמטה"]) ∧
    ((∃ inner : Bool, compatible g inner) ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g inner : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 4 = ["אמרו", "לו", "משם", "ראיה"] ∧
     (words.drop 23).take 5 = ["במינו", "היו", "אוגדין", "אותו", "מלמטה"]) ∧
    ((g = true ∧ ¬ compatible g inner) ↔ g = true ∧ inner = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases inner <;> decide

end Talmud.MeirGoldenBands
