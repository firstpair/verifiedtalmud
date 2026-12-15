import VerifiedTalmud.Catalog
/-! 11b:1. Treat completion of the reign as a necessary condition for this list. Compare a scope-only list with the two-condition model. -/
namespace Talmud.SolomonAndCompletionOfKingship
open Catalog

def words : List String := ["(סימן", "שסד\"ך)", "ותו", "ליכא", "והא", "איכא", "שלמה", "לא", "סליק", "מלכותיה"]

abbrev qualifies (worldwide completed : Bool) := worldwide && completed

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 6).take 1 = ["שלמה"]) else
  false

theorem textualCase (extent : Bool) :
    (inPassage «king-solomon» = true ∧
     (words.drop 4).take 3 = ["והא", "איכא", "שלמה"] ∧
     (words.drop 7).take 3 = ["לא", "סליק", "מלכותיה"]) ∧
    (qualifies extent false = false) := by
  refine ⟨by decide, ?_⟩
  cases extent <;> decide

theorem consequence (w c : Bool) :
    (inPassage «king-solomon» = true ∧
     (words.drop 7).take 3 = ["לא", "סליק", "מלכותיה"]) ∧
    (qualifies w c ≠ w ↔ w = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.SolomonAndCompletionOfKingship
