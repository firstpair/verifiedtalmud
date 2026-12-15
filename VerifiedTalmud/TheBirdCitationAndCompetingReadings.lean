import VerifiedTalmud.Catalog
/-! 139b:20. The first coordinate records acceptance of the wording in Ezekiel. The second records acceptance of the proposed inference under a further interpretive premise. The reply denies that the wording requires the objector’s construction. -/
namespace Talmud.TheBirdCitationAndCompetingReadings
open Catalog

def words : List String := ["תא", "שמע", "(יחזקאל", "לט,", "א)", "ואתה", "בן", "אדם", "אמור", "לצפור", "כל", "כנף", "מאי", "לאו", "כדאקשינן", "לא", "כדשנינן"]

abbrev allows56 (cited extra : Bool) := cited && extra
abbrev reading56 (extra : Bool) := (true,allows56 true extra)

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 2).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «ezekiel» = true ∧
     (words.drop 5).take 7 = ["ואתה", "בן", "אדם", "אמור", "לצפור", "כל", "כנף"]) ∧
    ((reading56 true).1 = (reading56 false).1 ∧ (reading56 true).2 ≠ (reading56 false).2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «ezekiel» = true ∧
     (words.drop 12).take 5 = ["מאי", "לאו", "כדאקשינן", "לא", "כדשנינן"]) ∧
    (allows56 c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheBirdCitationAndCompetingReadings
