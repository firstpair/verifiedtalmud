import VerifiedTalmud.Catalog
/-! 65b:15–16. The first flag says she bleeds continuously, the second that the flow passes from within the four nights (or the one night) to after them. Then she must examine herself; blood within the period is attributed to the hymen. The number is the night on which the wound heals. Following Beit Shammai, Rabbi Meir grants a minor girl no more than four nights even if the wound has not healed. Beit Hillel attribute blood to the wound until it heals. -/
namespace Talmud.FlowingBeyondFourNights
open Catalog

def paragraph15 : List String := ["ת\"ר", "וכולן", "שהיו", "שופעות", "דם", "ובאות", "מתוך", "ד'", "לילות", "לאחר", "ד'", "לילות", "מתוך", "הלילה", "לאחר", "הלילה", "כולן", "צריכות", "לבדוק", "את", "עצמן"]
def paragraph16 : List String := ["ובכולן", "ר\"מ", "מחמיר", "כדברי", "ב\"ש"]

def words : List String := paragraph15 ++ paragraph16
abbrev mustExamine (flowing crosses : Bool) : Bool := flowing && crosses
abbrev pureNights (p : Person) (healedAfter : Nat) : Nat := if p = «rabbi-meir» then min 4 healedAfter else healedAfter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 22).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (f c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 5 = ["כולן", "צריכות", "לבדוק", "את", "עצמן"]) ∧
    (mustExamine f c = true ↔ f = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 5 = ["ובכולן", "ר\"מ", "מחמיר", "כדברי", "ב\"ש"]) ∧
    (pureNights «rabbi-meir» 7 = 4 ∧ pureNights «rabbi-meir» 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlowingBeyondFourNights
