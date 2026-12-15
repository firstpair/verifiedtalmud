import VerifiedTalmud.Catalog
/-! 9b:6. The first input numbers the sighting, the flag says one follows Rav Yosef. Rav Sheisha draws no distinction between one sighting and two, so the first already counts. Rav Yosef holds that the first sighting confers only the impurity of a seminal emission, so only from the second sighting does it count toward zav status. Rabbi Yoḥanan teaches this distinction. -/
namespace Talmud.FirstSightingLikeAnEmission
open Catalog

def words : List String := ["סלקא", "דעתך", "אמינא", "כאתקפתא", "דרב", "שישא", "בריה", "דרב", "אידי", "קמ\"ל", "כדרב", "יוסף:"]

abbrev countsAsZavSighting (sightingIndex : Nat) (followsRavYosef : Bool) : Bool := if followsRavYosef then sightingIndex ≥ 2 else sightingIndex ≥ 1

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 4).take 5 = ["דרב", "שישא", "בריה", "דרב", "אידי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 2 = ["כדרב", "יוסף:"]) else
  false

theorem textualCase  :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 6 = ["כאתקפתא", "דרב", "שישא", "בריה", "דרב", "אידי"]) ∧
    (countsAsZavSighting 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 3 = ["קמ\"ל", "כדרב", "יוסף:"]) ∧
    (countsAsZavSighting 1 true = false ∧ countsAsZavSighting 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstSightingLikeAnEmission
