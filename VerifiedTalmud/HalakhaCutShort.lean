import VerifiedTalmud.Catalog
/-! 17a:1. I would stake my sons. The listener erred. -/
namespace Talmud.HalakhaCutShort
open Catalog

def words : List String := ["אקפח", "את", "בני", "שזו", "הלכה", "מקופחת", "ששמע", "השומע", "וטעה", "האיכר", "עובר", "ומרדעו", "על", "כתפו", "ואיהל", "צדו", "אחת", "על", "הקבר", "טימאו", "אותו", "משום", "כלים", "המאהילים", "על", "המת"]

abbrev misheard3833 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אקפח", "את", "בני", "שזו", "הלכה", "מקופחת"]) ∧
    (misheard3833 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["ששמע", "השומע", "וטעה"]) ∧
    (misheard3833 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalakhaCutShort
