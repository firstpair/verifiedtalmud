import VerifiedTalmud.Catalog
/-! 24a:15. Rabbi Elazar son of Rabbi Shimon. His ruling in the mishna. -/
namespace Talmud.SonOfShimonOnTheSinOffering
open Catalog

def words : List String := ["רבי", "אלעזר", "בר\"ש", "אומר", "וכו'"]

abbrev speaker3475 : String := "Rabbi Elazar son of Rabbi Shimon"

theorem textualCase  :
    ((words.drop 0).take 3 = ["רבי", "אלעזר", "בר\"ש"]) ∧
    (speaker3475 = "Rabbi Elazar son of Rabbi Shimon") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["אומר", "וכו'"]) ∧
    (speaker3475 = "Rabbi Elazar son of Rabbi Shimon") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonOfShimonOnTheSinOffering
