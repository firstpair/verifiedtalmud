import VerifiedTalmud.Catalog
/-! 11b:9. Parse the singular speech verb separately from Rav Ḥisda’s title and name. Check the remaining words of the cited unit. The introduction alone supplies no ruling. -/
namespace Talmud.HisdaIntroducesTheNextTeachingInTaanit
open Catalog

def words : List String := ["אמר", "רב", "חסדא"]

abbrev speaker := words.drop 1

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) ∧
    (words.head? = some "אמר" ∧ speaker = ["רב","חסדא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 1).take 2 = ["רב", "חסדא"]) ∧
    (speaker.drop 2 = [] ∧ speaker.getLast? = some "חסדא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisdaIntroducesTheNextTeachingInTaanit
