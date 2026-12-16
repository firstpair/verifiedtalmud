import VerifiedTalmud.Catalog
/-! 95a:6. The first route uses water from washing vessels in different parts of the house. The second uses Rabbi Shimon’s treatment of unintended leveling. The flags mark availability of these routes. Deliberately sprinkling water is distinguished from intending to smooth the floor. Compare the two grounds in the circumstances of this passage. -/
namespace Talmud.SprinklingAndUnintendedLeveling
open Catalog

def words : List String := ["תנא", "אשה", "חכמה", "מרבצת", "ביתה", "בשבת", "והאידנא", "דסבירא", "לן", "כר'", "שמעון", "שרי", "אפי'", "לכתחלה:"]

abbrev routes865 (washing intendsLevel : Bool) := (washing && !intendsLevel, !intendsLevel)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 1 = ["שמעון"]) else
  false

theorem textualCase (intends : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["תנא", "אשה", "חכמה", "מרבצת", "ביתה", "בשבת"]) ∧
    ((routes865 true intends).1 = true → (routes865 true intends).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases intends <;> decide

theorem consequence (washing intends : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 8 = ["והאידנא", "דסבירא", "לן", "כר'", "שמעון", "שרי", "אפי'", "לכתחלה:"]) ∧
    ((routes865 washing intends).1 ≠ (routes865 washing intends).2 ↔ washing = false ∧ intends = false) := by
  refine ⟨by decide, ?_⟩
  cases washing <;> cases intends <;> decide

end Talmud.SprinklingAndUnintendedLeveling
