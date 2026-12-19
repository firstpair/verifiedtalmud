import VerifiedTalmud.Catalog
/-! 43b:15. At four hours. Rises and falls. -/
namespace Talmud.ShadowOfTheReed
open Catalog

def words : List String := ["הרוצה", "שלא", "תשרה", "חיה", "רעה", "בצל", "קבר", "נועץ", "קנה", "בד'", "שעות", "ביום", "ויראה", "להיכן", "צלו", "נוטה", "משפיע", "ועולה", "משפיע", "ויורד"]

abbrev shadow4505 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 5 = ["נועץ", "קנה", "בד'", "שעות", "ביום"]) ∧
    (shadow4505 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["משפיע", "ועולה", "משפיע", "ויורד"]) ∧
    (shadow4505 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShadowOfTheReed
