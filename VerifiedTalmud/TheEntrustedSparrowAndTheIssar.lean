import VerifiedTalmud.Catalog
/-! 99b:7. The school of Rabbi Yishmael’s parable rejects the servant’s supposition of one issar. Keep loss of life and monetary compensation distinct in the parable. -/
namespace Talmud.TheEntrustedSparrowAndTheIssar
open Catalog

def words : List String := ["תנא", "דבי", "רבי", "ישמעאל", "משל", "לאדם", "שמסר", "צפור", "דרור", "לעבדו", "אמר", "כמדומה", "אתה", "שאם", "אתה", "מאבדה", "שאני", "נוטל", "ממך", "איסר", "בדמיה", "נשמתך", "אני", "נוטל", "ממך:"]

inductive Consequence where | price (coins : Nat) | life deriving DecidableEq
abbrev warning (lost : Bool) := if lost then some Consequence.life else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 8 = ["שאם", "אתה", "מאבדה", "שאני", "נוטל", "ממך", "איסר", "בדמיה"]) ∧
    (warning true ≠ some (.price 1)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 21).take 4 = ["נשמתך", "אני", "נוטל", "ממך:"]) ∧
    (warning true = some .life ∧ warning true ≠ some (.price n)) := by
  refine ⟨by decide, ?_⟩
  simp [warning]

end Talmud.TheEntrustedSparrowAndTheIssar
