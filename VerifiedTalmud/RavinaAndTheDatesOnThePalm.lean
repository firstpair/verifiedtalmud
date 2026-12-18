import VerifiedTalmud.Catalog
import VerifiedTalmud.PublicNoticeAndThePrayerForMercy
/-! 78a:3. The preceding baraita links public notice of distress to the community asking for mercy. Ravina applies that rationale to displaying the fruit. This checks the cited wording without claiming an agricultural effect. Model the proposed communication only. The display adds information if understood and the public has no other notice. Awareness does not guarantee an answer to prayer. -/
namespace Talmud.RavinaAndTheDatesOnThePalm
open Catalog

def words : List String := ["אמר", "רבינא", "כמאן", "תלינן", "כובסא", "בדיקלא", "כמאן", "כי", "האי", "תנא:"]

abbrev notice1441 := Talmud.PublicNoticeAndThePrayerForMercy.notice128
abbrev reaches1441 (display understood otherNotice : Bool) := (display && understood) || otherNotice

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 10 = ["אמר", "רבינא", "כמאן", "תלינן", "כובסא", "בדיקלא", "כמאן", "כי", "האי", "תנא:"]) ∧
    (notice1441 = ["צריך","להודיע","לרבים","ורבים","מבקשים","עליו","רחמים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u n : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 3 = ["תלינן", "כובסא", "בדיקלא"]) ∧
    (reaches1441 true u n ≠ reaches1441 false u n ↔ u = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases n <;> decide

end Talmud.RavinaAndTheDatesOnThePalm
