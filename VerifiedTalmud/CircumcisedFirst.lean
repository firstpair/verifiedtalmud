import VerifiedTalmud.Catalog
/-! 62b:17. The flag says whether circumcised came first. Disqualified. -/
namespace Talmud.CircumcisedFirst
open Catalog

def words : List String := ["תניא", "אחרים", "אומרים", "הקדים", "מולים", "לערלים", "כשר", "ערלים", "למולים", "פסול", "מאי", "שנא", "מולין", "לערלים", "דכשר", "דכולה", "ערלה", "בעינן", "וליכא", "ערלים", "למולין", "נמי", "כולה", "ערלה", "בעינן", "וליכא"]

abbrev valid2927 (circumcisedFirst : Bool) : Bool := circumcisedFirst

theorem textualCase  :
    ((words.drop 3).take 4 = ["הקדים", "מולים", "לערלים", "כשר"]) ∧
    (valid2927 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["ערלים", "למולים", "פסול"]) ∧
    (valid2927 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CircumcisedFirst
