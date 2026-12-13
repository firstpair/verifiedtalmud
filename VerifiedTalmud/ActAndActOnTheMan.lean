import VerifiedTalmud.Catalog
/-! 104b:1. Rabbi Akiva limits the proposed test for an indispensable act of ḥalitzah to an act done to the man. The readings differ exactly on acts outside that narrower category. Every act required by the narrower reading is required under the broader reading too. Applying the location test alone could not make a non-action indispensable. -/
namespace Talmud.ActAndActOnTheMan
open Catalog

def words : List String := ["אמר", "ליה", "רבי", "אלעזר", "(דברים", "כה,", "ט)", "ככה", "יעשה", "כל", "דבר", "שהוא", "מעשה", "מעכב", "א\"ל", "רבי", "עקיבא", "משם", "ראיה", "ככה", "יעשה", "לאיש", "כל", "דבר", "שהוא", "מעשה", "באיש"]

def indispensable (narrow act onMan : Bool) := act && (!narrow || onMan)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 15).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (a m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 7 = ["ככה", "יעשה", "כל", "דבר", "שהוא", "מעשה", "מעכב"] ∧
     (words.drop 19).take 8 = ["ככה", "יעשה", "לאיש", "כל", "דבר", "שהוא", "מעשה", "באיש"]) ∧
    (indispensable false a m ≠ indispensable true a m ↔ a = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

theorem consequence (a m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 8 = ["ככה", "יעשה", "לאיש", "כל", "דבר", "שהוא", "מעשה", "באיש"]) ∧
    ((indispensable true a m = true → indispensable false a m = true) ∧ indispensable true false m = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.ActAndActOnTheMan
