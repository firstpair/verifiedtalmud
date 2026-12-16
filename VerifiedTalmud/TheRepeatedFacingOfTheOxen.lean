import VerifiedTalmud.Catalog
/-! 62b:9. Rami bar Yeḥizkiya’s quotation above describes four groups of oxen. Grant the objection one occurrence for the description. A repeated term still leaves at least one further occurrence. The preceding argument compares a south approach facing north with a north approach facing south. Both can turn east, but only the south approach can do so by a right turn. -/
namespace Talmud.TheRepeatedFacingOfTheOxen
open Catalog

def words : List String := ["ההוא", "מיבעי", "ליה", "לגופיה", "א\"כ", "פונים", "פונים", "למה", "לי"]

abbrev extra978 (uses : Nat) := uses - 1
abbrev east978 (southRamp rightTurn : Bool) := southRamp = rightTurn

def inPassage (p : Person) : Bool :=
  if p = «rami-b-yechezkel» then decide ((words.drop 5).take 2 = ["פונים", "פונים"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rami-b-yechezkel» = true ∧
     (words.drop 0).take 9 = ["ההוא", "מיבעי", "ליה", "לגופיה", "א\"כ", "פונים", "פונים", "למה", "לי"]) ∧
    (0 < extra978 n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold extra978
  omega

theorem consequence (s : Bool) :
    (inPassage «rami-b-yechezkel» = true ∧
     (words.drop 5).take 4 = ["פונים", "פונים", "למה", "לי"]) ∧
    (east978 s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheRepeatedFacingOfTheOxen
