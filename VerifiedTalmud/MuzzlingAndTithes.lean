import VerifiedTalmud.Catalog
/-! 90a:2. The flags say whether it is threshing and whether the cow is a Jew’s. No violation. -/
namespace Talmud.MuzzlingAndTithes
open Catalog

def words : List String := ["ורמינהי", "פרות", "המרכסות", "בתבואה", "אינו", "עובר", "משום", "בל", "תחסום", "והדשות", "בתרומה", "ומעשר", "עובר", "משום", "בל", "תחסום", "ונכרי", "הדש", "בפרתו", "של", "ישראל", "אינו", "עובר", "משום", "בל", "תחסום", "וישראל", "הדש", "בפרתו", "של", "נכרי", "עובר", "משום", "בל", "תחסום", "קשיא", "תרומה", "אתרומה", "קשיא", "מעשר", "אמעשר"]

abbrev violates2853 (threshing : Bool) (jewishOwner : Bool) : Bool := threshing && jewishOwner

theorem textualCase  :
    ((words.drop 1).take 12 = ["פרות", "המרכסות", "בתבואה", "אינו", "עובר", "משום", "בל", "תחסום", "והדשות", "בתרומה", "ומעשר", "עובר"]) ∧
    (violates2853 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 10 = ["ונכרי", "הדש", "בפרתו", "של", "ישראל", "אינו", "עובר", "משום", "בל", "תחסום"]) ∧
    (violates2853 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MuzzlingAndTithes
