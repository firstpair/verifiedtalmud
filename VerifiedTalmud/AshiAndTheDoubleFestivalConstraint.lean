import VerifiedTalmud.Catalog
/-! 84a:2. Ashi counts positive rest alongside the prohibition. Counting only the negative command misses that combination. The guard represents Ashi’s specific bar to displacement. It persists in the presence of the competing duty. No general priority rule for single commands is inferred. -/
namespace Talmud.AshiAndTheDoubleFestivalConstraint
open Catalog

def words : List String := ["רב", "אשי", "אמר", "(ויקרא", "כג,", "ג)", "שבתון", "די\"ט", "עשה", "הוא", "ואין", "עשה", "דוחה", "לא", "תעשה", "ועשה:"]

abbrev combined (rest prohibition : Bool) := rest && prohibition

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 4 = ["שבתון", "די\"ט", "עשה", "הוא"]) ∧
    (combined true true = true ∧ combined false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 10).take 6 = ["ואין", "עשה", "דוחה", "לא", "תעשה", "ועשה:"]) ∧
    ((d && !combined true true) = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AshiAndTheDoubleFestivalConstraint
