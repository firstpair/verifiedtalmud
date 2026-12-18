import VerifiedTalmud.Catalog
/-! 143a:1. He nodded; the flag says whether the gift is phrased “acquire like a donkey”. No. -/
namespace Talmud.AcquireLikeADonkey
open Catalog

def words : List String := ["וכרכיש", "בה", "רישיה", "בי", "מדרשא", "אזל", "לגביה", "א\"ל", "אילו", "א\"ל", "קני", "כחמור", "מי", "קני"]

abbrev acquires2491 (likeDonkey : Bool) : Bool := !likeDonkey

theorem textualCase  :
    ((words.drop 0).take 5 = ["וכרכיש", "בה", "רישיה", "בי", "מדרשא"]) ∧
    (acquires2491 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["אילו", "א\"ל", "קני", "כחמור", "מי", "קני"]) ∧
    (acquires2491 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AcquireLikeADonkey
