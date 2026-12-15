import VerifiedTalmud.Catalog
/-! 6a:11. A marker represents the post or beam. Both place a door at the first end. Only Beit Shammai places another at the second end. They agree on the marker at the other end. A doorway frame and a door are distinct in the comparison. -/
namespace Talmud.DoorsAtTheTwoEnds
open Catalog

def words : List String := ["ת\"ר", "כיצד", "מערבין", "דרך", "רה\"ר", "עושה", "צורת", "הפתח", "מכאן", "ולחי", "וקורה", "מכאן", "חנניה", "אומר", "ב\"ש", "אומרים", "עושה", "דלת", "מכאן", "ודלת", "מכאן", "וכשהוא", "יוצא", "ונכנס", "נועל", "ב\"ה", "אומרים", "עושה", "דלת", "מכאן", "ולחי", "וקורה", "מכאן"]

inductive EndForm where | frame | marker | door deriving DecidableEq
abbrev ends (shammai : Bool) := (EndForm.door, if shammai then EndForm.door else EndForm.marker)
abbrev opening := (EndForm.frame,EndForm.marker)

def inPassage (p : Person) : Bool :=
  if p = «hananyah» then decide ((words.drop 12).take 1 = ["חנניה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «hananyah» = true ∧
     (words.drop 12).take 9 = ["חנניה", "אומר", "ב\"ש", "אומרים", "עושה", "דלת", "מכאן", "ודלת", "מכאן"] ∧
     (words.drop 25).take 8 = ["ב\"ה", "אומרים", "עושה", "דלת", "מכאן", "ולחי", "וקורה", "מכאן"]) ∧
    ((ends s).1 = .door ∧ ((ends s).2 = .door ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «hananyah» = true ∧
     (words.drop 5).take 7 = ["עושה", "צורת", "הפתח", "מכאן", "ולחי", "וקורה", "מכאן"]) ∧
    (opening.2 = (ends false).2 ∧ opening.1 ≠ (ends false).1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoorsAtTheTwoEnds
