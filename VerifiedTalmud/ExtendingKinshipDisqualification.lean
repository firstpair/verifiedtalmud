import VerifiedTalmud.Catalog
/-! 28a:27–28. For the disputed extension only, the first coordinate counts descent through one brother and the second through the other. Rav includes third against first. Rabbi Elazar extends the witness restriction from third against first to third against second. The model fixes the more distant witness at generation three. -/
namespace Talmud.ExtendingKinshipDisqualification
open Catalog

def paragraph27 : List String := ["מאי", "טעמא", "דרב", "דאמר", "קרא", "לא", "יומתו", "אבות", "על", "בנים", "ובנים", "לרבות", "דור", "אחר"]
def paragraph28 : List String := ["ורבי", "אלעזר", "על", "בנים", "אמר", "רחמנא", "פסולי", "דאבות", "שדי", "אבנים"]

def words : List String := paragraph27 ++ paragraph28
abbrev kin234 (first second : Nat) := (first ≤ 3 ∧ second ≤ 1, first ≤ 3 ∧ second ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["דרב"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 14).take 2 = ["ורבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 3 = ["מאי", "טעמא", "דרב"] ∧
     (words.drop 10).take 4 = ["ובנים", "לרבות", "דור", "אחר"]) ∧
    ((kin234 3 1).1 ∧ ¬ (kin234 3 2).1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 14).take 10 = ["ורבי", "אלעזר", "על", "בנים", "אמר", "רחמנא", "פסולי", "דאבות", "שדי", "אבנים"]) ∧
    ((kin234 3 1).2 ∧ (kin234 3 2).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExtendingKinshipDisqualification
