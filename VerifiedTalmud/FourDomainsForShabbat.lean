import VerifiedTalmud.Catalog
/-! 6a:9. Four. Private, public, karmelit and exempt. -/
namespace Talmud.FourDomainsForShabbat
open Catalog

def words : List String := ["ת\"ר", "ד'", "רשויות", "לשבת", "רה\"י", "ורה\"ר", "וכרמלית", "ומקום", "פטור"]

abbrev domains2833 : List String := ["private","public","karmelit","exempt"]

theorem textualCase  :
    ((words.drop 0).take 4 = ["ת\"ר", "ד'", "רשויות", "לשבת"]) ∧
    (domains2833.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["רה\"י", "ורה\"ר", "וכרמלית", "ומקום", "פטור"]) ∧
    (domains2833.getLast? = some "exempt") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourDomainsForShabbat
