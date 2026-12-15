import VerifiedTalmud.Catalog
/-! 11a:23. Compare the actual phrase with the proposed less specific construction in Rabbi Eliezer’s derivation. Assume a one-log offering and whole log units. Designating both for this offering does not enlarge the requirement. -/
namespace Talmud.ThePossessiveInItsOil
open Catalog

def words : List String := ["ומנא", "ליה", "לר'", "אליעזר", "הא", "אמר", "רבא", "מתני'", "קשיתיה", "מאי", "איריא", "דתני", "ריבה", "שמנה", "ליתני", "ריבה", "לה", "שמן", "אלא", "הא", "קמ\"ל", "דאע\"ג", "דהפריש", "לה", "שני", "לוגין:"]

abbrev stated := (words.drop 12).take 2
abbrev alternative := (words.drop 15).take 3
abbrev excess (required used : Nat) := required < used

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["לר'", "אליעזר"]) else
  if p = «rava» then decide ((words.drop 6).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["ומנא", "ליה", "לר'", "אליעזר", "הא", "אמר", "רבא"] ∧
     (words.drop 12).take 6 = ["ריבה", "שמנה", "ליתני", "ריבה", "לה", "שמן"]) ∧
    (stated = ["ריבה","שמנה"] ∧ alternative = ["ריבה","לה","שמן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (used : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 5 = ["דאע\"ג", "דהפריש", "לה", "שני", "לוגין:"]) ∧
    (used ≤ 2 → (excess 1 used ↔ used = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold excess; omega

end Talmud.ThePossessiveInItsOil
