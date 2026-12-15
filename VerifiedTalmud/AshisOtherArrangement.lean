import VerifiedTalmud.Catalog
/-! 33b:9. Encode Ravina’s proposed precedence strictly. Ashi infers that the other arrangement is already there. Use discrete times. The existence condition permits equality and therefore supplies no lower bound of one full unit. -/
namespace Talmud.AshisOtherArrangement
open Catalog

def words : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "האי", "בבקר", "בבקר", "דעצים", "מי", "מייתר", "הא", "מיבעי", "ליה", "לגופיה", "דקאמר", "רחמנא", "נקדמו", "למערכה", "שניה", "של", "קטורת", "אמר", "ליה", "ולאו", "מי", "אוקימנא", "עליה", "ולא", "על", "חברתה", "מכלל", "דאיתה", "לחברתה"]

abbrev already (second logs : Nat) := second ≤ logs
abbrev logsFirst (second logs : Nat) := logs < second

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (s l : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 17).take 5 = ["נקדמו", "למערכה", "שניה", "של", "קטורת"] ∧
     (words.drop 31).take 3 = ["מכלל", "דאיתה", "לחברתה"]) ∧
    (already s l ↔ ¬ logsFirst s l) := by
  refine ⟨by decide, ?_⟩
  unfold already logsFirst
  omega

theorem consequence (t : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 27).take 7 = ["עליה", "ולא", "על", "חברתה", "מכלל", "דאיתה", "לחברתה"]) ∧
    (already t t ∧ ¬ (t + 1 ≤ t)) := by
  refine ⟨by decide, ?_⟩
  unfold already
  omega

end Talmud.AshisOtherArrangement
