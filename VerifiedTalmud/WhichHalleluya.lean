import VerifiedTalmud.Catalog
/-! 117b:3. The flag says whether the plain word would be ambiguous. Naming “a joyful mother of children” would remove the ambiguity; the difficulty stands. -/
namespace Talmud.WhichHalleluya
open Catalog

def words : List String := ["ונימא", "עד", "הללויה", "וכי", "תימא", "דלא", "ידעינן", "הי", "הללויה", "ונימא", "הללויה", "של", "אם", "הבנים", "שמחה", "קשיא"]

abbrev named2473 (ambiguous : Bool) : Bool := !ambiguous

theorem textualCase  :
    ((words.drop 0).take 9 = ["ונימא", "עד", "הללויה", "וכי", "תימא", "דלא", "ידעינן", "הי", "הללויה"]) ∧
    (named2473 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["ונימא", "הללויה", "של", "אם", "הבנים", "שמחה", "קשיא"]) ∧
    (named2473 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichHalleluya
