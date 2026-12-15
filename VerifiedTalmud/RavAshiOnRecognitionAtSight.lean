import VerifiedTalmud.Catalog
/-! 96a:4. Certainty levels: 2 recognized by sight, 1 only by marks (in doubt), 0 neither. Rav Ashi says one sent with marks may or may not know him. First flag: the agent knows him by sight; second: he has marks. Whoever knows him by sight recognizes him on seeing him, which marks alone never guarantee. -/
namespace Talmud.RavAshiOnRecognitionAtSight
open Catalog

def words : List String := ["אמר", "רב", "אשי", "תדע", "דאילו", "א\"ל", "איניש", "לשלוחיה", "קרייה", "לפלניא", "דהאי", "סימניה", "והאי", "סימניה", "ספק", "ידע", "ליה", "ספק", "לא", "ידע", "ליה", "ואילו", "אית", "ליה", "טביעות", "עינא", "בגויה", "כי", "חזי", "ליה", "ידע", "ליה:"]

abbrev recognition (visual marks : Bool) : Nat := if visual then 2 else if marks then 1 else 0
abbrev visualPreferred (v m : Bool) : Bool := decide (recognition false m < recognition v false) || !v

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 14).take 7 = ["ספק", "ידע", "ליה", "ספק", "לא", "ידע", "ליה"]) ∧
    (recognition true false = 2 ∧ recognition false true = 1 ∧ recognition false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 27).take 5 = ["כי", "חזי", "ליה", "ידע", "ליה:"]) ∧
    (visualPreferred true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RavAshiOnRecognitionAtSight
