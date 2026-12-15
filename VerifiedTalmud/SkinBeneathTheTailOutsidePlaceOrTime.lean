import VerifiedTalmud.Catalog
/-! 122b:6. The flags mark intent to burn an olive-bulk of the skin beneath the tail outside its place and outside its time. Intent about the place disqualifies the burnt offering but carries no karet. With the same flags: intent about the time makes the offering piggul, and one who eats it is liable to karet. The skin therefore counts as part of the flesh. -/
namespace Talmud.SkinBeneathTheTailOutsidePlaceOrTime
open Catalog

def words : List String := ["דתניא", "השוחט", "את", "העולה", "להקטיר", "כזית", "מעור", "שתחת", "האליה", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת"]

abbrev disqualified (outsidePlace outsideTime : Bool) := outsidePlace || outsideTime
abbrev karet (outsidePlace outsideTime : Bool) := outsideTime && !outsidePlace

theorem textualCase (t : Bool) :
    ((words.drop 9).take 6 = ["חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"]) ∧
    (disqualified true t = true ∧ karet true false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p : Bool) :
    ((words.drop 15).take 6 = ["חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת"]) ∧
    (karet false true = true ∧ disqualified false true = true ∧ disqualified false false = false ∧ karet p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SkinBeneathTheTailOutsidePlaceOrTime
