import VerifiedTalmud.Catalog
/-! 3:7:4. Even so. Nullify. -/
namespace Talmud.ReturnToDestroyOrNullify
open Catalog

def words : List String := ["אפילו", "יָכוֹל", "לַחֲזוֹר", "וּלְבָעֵר", "וְלֵילֵךְ", "וּלְהַצִּיל.", "אפילו", "יָכוֹל", "לֵילֵךְ", "וְלִשְׁבּוֹת", "לַחֲזוֹר", "וּלְבַטֵּל."]

abbrev nullify4560 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אפילו", "יָכוֹל", "לַחֲזוֹר", "וּלְבָעֵר", "וְלֵילֵךְ", "וּלְהַצִּיל."]) ∧
    (nullify4560 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 2 = ["לַחֲזוֹר", "וּלְבַטֵּל."]) ∧
    (nullify4560 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturnToDestroyOrNullify
