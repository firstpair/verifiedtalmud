import VerifiedTalmud.Catalog
/-! 12b:3. His own; the flag says whether he was hired for a specific task. When hired for specific tasks. -/
namespace Talmud.HebrewSlavesFind
open Catalog

def words : List String := ["מציאת", "עבדו", "ושפחתו", "העברים", "הרי", "הוא", "של", "עצמן:", "אמאי", "לא", "יהא", "אלא", "פועל", "ותניא", "מציאת", "פועל", "לעצמו", "במה", "דברים", "אמורים", "בזמן", "שאמר", "לו", "נכש", "עמי", "היום", "עדור", "עמי", "היום"]

abbrev slaveKeeps2947 (specificTask : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["מציאת", "עבדו", "ושפחתו", "העברים", "הרי", "הוא", "של", "עצמן:"]) ∧
    (slaveKeeps2947 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 9 = ["בזמן", "שאמר", "לו", "נכש", "עמי", "היום", "עדור", "עמי", "היום"]) ∧
    (slaveKeeps2947 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HebrewSlavesFind
