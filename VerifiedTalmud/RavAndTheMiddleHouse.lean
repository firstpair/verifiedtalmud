import VerifiedTalmud.Catalog
/-! 75b:16. Index the three houses between the courtyards from one. A house reached through an intervening house from each end must be the middle house, and the middle house satisfies both requirements. Rav’s symmetric description gives a single interior destination. From the left and right houses, the two distances must each be one edge. -/
namespace Talmud.RavAndTheMiddleHouse
open Catalog

def words : List String := ["א\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "ב'", "חצירות", "וג'", "בתים", "ביניהן", "זה", "בא", "דרך", "זה", "ונותן", "עירובו", "בזה", "וזה", "בא", "דרך", "זה", "ונותן", "עירובו", "בזה"]

def fromBoth (i : Nat) := i > 1 ∧ i < 3

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 3).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((words.drop 7).take 1 = ["רב"]) else
  false

theorem textualCase (i : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 5 = ["ב'", "חצירות", "וג'", "בתים", "ביניהן"] ∧
     (words.drop 13).take 7 = ["זה", "בא", "דרך", "זה", "ונותן", "עירובו", "בזה"]) ∧
    (fromBoth i ↔ i = 2) := by
  refine ⟨by decide, ?_⟩
  unfold fromBoth
  omega

theorem consequence (i : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 14 = ["זה", "בא", "דרך", "זה", "ונותן", "עירובו", "בזה", "וזה", "בא", "דרך", "זה", "ונותן", "עירובו", "בזה"]) ∧
    (fromBoth i → i-1 = 3-i ∧ i-1 = 1) := by
  refine ⟨by decide, ?_⟩
  rw [(textualCase i).2]
  rintro rfl; decide

end Talmud.RavAndTheMiddleHouse
