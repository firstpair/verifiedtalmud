import VerifiedTalmud.Catalog
/-! 72b:17–18. The corrected reading selects the place actually inhabited among the houses. For a fixed location, two distinct indices cannot both qualify. The continuation on 73a gives Rav’s eating location and Shmuel’s sleeping location. Test the sleeping site under both definitions. -/
namespace Talmud.ThePlaceOfResidenceAmongSeveralHouses
open Catalog

def paragraph17 : List String := ["בית", "דירה", "סלקא", "דעתך", "אלא", "אימא", "מקום", "דירה"]
def paragraph18 : List String := ["מאי", "מקום", "דירה", "רב", "אמר"]

def words : List String := paragraph17 ++ paragraph18
abbrev counted126 (site home : Nat) := site = home

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 1 = ["רב"]) else
  false

theorem textualCase (i j h : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 8 = ["בית", "דירה", "סלקא", "דעתך", "אלא", "אימא", "מקום", "דירה"]) ∧
    (counted126 i h → counted126 j h → i = j) := by
  refine ⟨by decide, ?_⟩
  unfold counted126
  omega

theorem consequence (s e : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 8).take 5 = ["מאי", "מקום", "דירה", "רב", "אמר"]) ∧
    ((counted126 s s ∧ ¬ counted126 s e) ↔ s ≠ e) := by
  refine ⟨by decide, ?_⟩
  unfold counted126
  omega

end Talmud.ThePlaceOfResidenceAmongSeveralHouses
