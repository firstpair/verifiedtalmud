import VerifiedTalmud.Catalog
/-! 85b:7. Assume a valid document with the specified condition. None denotes that no escape occurs. Model effect from the escape itself, with no further condition or waiting period. -/
namespace Talmud.EscapeConditionInTheReleaseDocument
open Catalog

def words : List String := ["מאי", "אונו", "אמר", "רב", "ששת", "דכתב", "ליה", "לכשתברח", "ממנו", "אין", "לי", "עסק", "בך:"]

abbrev effectiveAt (escape : Option Nat) (day : Nat) : Prop := ∃ e, escape = some e ∧ e ≤ day

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 3).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 2).take 7 = ["אמר", "רב", "ששת", "דכתב", "ליה", "לכשתברח", "ממנו"]) ∧
    (¬ effectiveAt none d) := by
  refine ⟨by decide, ?_⟩
  simp [effectiveAt]

theorem consequence (e d : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 4 = ["אין", "לי", "עסק", "בך:"]) ∧
    (effectiveAt (some e) d ↔ e ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [effectiveAt]

end Talmud.EscapeConditionInTheReleaseDocument
