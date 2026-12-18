import VerifiedTalmud.Catalog
/-! 17b:2. Two pieces, one forbidden. A provisional guilt offering. -/
namespace Talmud.UncertainGuiltOffering
open Catalog

def words : List String := ["שומן", "וחלב", "לפניו", "ואכל", "אחד", "מהן", "ואינו", "יודע", "איזה", "מהן", "אכל", "אשתו", "ואחותו", "עמו", "בבית", "שגג", "באחת", "מהן", "ואינו", "יודע", "באיזו", "מהן", "שגג", "שבת", "ויום", "חול", "ועשה", "מלאכה", "באחד", "מהן", "ואינו", "יודע", "באיזו", "מהן", "עשה", "מביא", "אשם", "תלוי"]

abbrev provisional2632 (pieces forbidden : Nat) : Bool := pieces == 2 && forbidden == 1

theorem textualCase  :
    ((words.drop 0).take 11 = ["שומן", "וחלב", "לפניו", "ואכל", "אחד", "מהן", "ואינו", "יודע", "איזה", "מהן", "אכל"]) ∧
    (provisional2632 2 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 3 = ["מביא", "אשם", "תלוי"]) ∧
    (provisional2632 2 1 = true ∧ provisional2632 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncertainGuiltOffering
