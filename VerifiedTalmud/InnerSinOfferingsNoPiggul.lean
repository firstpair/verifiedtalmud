import VerifiedTalmud.Catalog
/-! 14a:1. The flag says whether the blood is on the outer altar. No piggul. -/
namespace Talmud.InnerSinOfferingsNoPiggul
open Catalog

def words : List String := ["כל", "שאינו", "על", "מזבח", "החיצון", "כשלמים", "אין", "בו", "משום", "פיגול"]

abbrev piggul3173 (outerAltar : Bool) : Bool := outerAltar

theorem textualCase  :
    ((words.drop 0).take 6 = ["כל", "שאינו", "על", "מזבח", "החיצון", "כשלמים"]) ∧
    (piggul3173 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["אין", "בו", "משום", "פיגול"]) ∧
    (piggul3173 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InnerSinOfferingsNoPiggul
