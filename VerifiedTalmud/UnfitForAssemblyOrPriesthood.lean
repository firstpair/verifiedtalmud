import VerifiedTalmud.Catalog
/-! 68a:7. The flag says whether it is the latter clause. First clause, assembly; latter, priesthood. -/
namespace Talmud.UnfitForAssemblyOrPriesthood
open Catalog

def words : List String := ["והא", "מדקתני", "סיפא", "אם", "אינן", "ראוין", "לבא", "בישראל", "הרי", "אלו", "פוסלים", "מכלל", "דרישא", "לאו", "בפסולים", "עסקינן", "רישא", "פסולי", "קהל", "סיפא", "פסולי", "כהונה:"]

abbrev clause2870 (latter : Bool) : String := if latter then "priesthood" else "assembly"

theorem textualCase  :
    ((words.drop 0).take 3 = ["והא", "מדקתני", "סיפא"]) ∧
    (clause2870 true = "priesthood") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 6 = ["רישא", "פסולי", "קהל", "סיפא", "פסולי", "כהונה:"]) ∧
    (clause2870 false = "assembly") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnfitForAssemblyOrPriesthood
